/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G016.Coordinates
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
def q11EdgeS003G016082P02U : Rat := ((148145120926130082389 : Rat) / 79343669753721805000)
def q11EdgeS003G016082P02LogArgument : Rat := ((22446260139803058177512575365855927947321 : Rat) / 6295417929987668396101649332458025000000)
def q11EdgeS003G016082P02AtanArgument : Rat := ((148145120926130082389 : Rat) / 22344647806250000000)
theorem q11EdgeS003G016082P02U_exact : q11EdgeS003G016082X - pinnedEdge 2 = q11EdgeS003G016082P02U := by
  have hBridge1 : q11EdgeS003G016082X = N3.frac (187816955802990984889) (79343669753721805000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187816955802990984889 : Int) * 32 - (16 : Int) * 79343669753721805000) * (79343669753721805000 : Int) = (148145120926130082389 : Int) * 79343669753721805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G016082X - pinnedEdge 2) = N3.frac (148145120926130082389) (79343669753721805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G016082P02U = N3.frac (148145120926130082389) (79343669753721805000) := rfl
  have hInt9 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (148145120926130082389 : Int) * 79343669753721805000 = (148145120926130082389 : Int) * 79343669753721805000 := rfl
  have hBridge12 : (q11EdgeS003G016082X - pinnedEdge 2) = q11EdgeS003G016082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G016082P02LogArgument_exact : q11EdgeS003G016082P02U ^ 2 + q11EdgeS003G016082Y ^ 2 = q11EdgeS003G016082P02LogArgument := by
  have hBridge1 : q11EdgeS003G016082P02U = N3.frac (148145120926130082389) (79343669753721805000) := rfl
  have hInt2 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148145120926130082389 : Int) * (148145120926130082389 : Int) * (6295417929987668396101649332458025000000 : Int) = (21946976854217705239973512865855927947321 : Int) * 79343669753721805000 * 79343669753721805000 := rfl
  have hBridge6 : (q11EdgeS003G016082P02U * q11EdgeS003G016082P02U) = N3.frac (21946976854217705239973512865855927947321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P02U ^ 2) = (q11EdgeS003G016082P02U * q11EdgeS003G016082P02U) := pow_two q11EdgeS003G016082P02U
  have hBridge8 : (q11EdgeS003G016082P02U ^ 2) = N3.frac (21946976854217705239973512865855927947321) (6295417929987668396101649332458025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt10 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (251816717199506735844065973298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4468929561250000 : Int) * (4468929561250000 : Int) * (251816717199506735844065973298321 : Int) = (19971331423414117501562500000000 : Int) * 15868733950744361 * 15868733950744361 := rfl
  have hBridge14 : (q11EdgeS003G016082Y * q11EdgeS003G016082Y) = N3.frac (19971331423414117501562500000000) (251816717199506735844065973298321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G016082Y ^ 2) = (q11EdgeS003G016082Y * q11EdgeS003G016082Y) := pow_two q11EdgeS003G016082Y
  have hBridge16 : (q11EdgeS003G016082Y ^ 2) = N3.frac (19971331423414117501562500000000) (251816717199506735844065973298321) := hBridge15.trans hBridge14
  have hInt17 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (251816717199506735844065973298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((21946976854217705239973512865855927947321 : Int) * 251816717199506735844065973298321 + (19971331423414117501562500000000 : Int) * 6295417929987668396101649332458025000000) * (6295417929987668396101649332458025000000 : Int) = (22446260139803058177512575365855927947321 : Int) * 6295417929987668396101649332458025000000 * 251816717199506735844065973298321 := rfl
  have hBridge21 : ((q11EdgeS003G016082P02U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = N3.frac (22446260139803058177512575365855927947321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G016082P02LogArgument = N3.frac (22446260139803058177512575365855927947321) (6295417929987668396101649332458025000000) := rfl
  have hInt23 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22446260139803058177512575365855927947321 : Int) * 6295417929987668396101649332458025000000 = (22446260139803058177512575365855927947321 : Int) * 6295417929987668396101649332458025000000 := rfl
  have hBridge26 : ((q11EdgeS003G016082P02U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = q11EdgeS003G016082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G016082P02AtanArgument_exact : q11EdgeS003G016082P02U / q11EdgeS003G016082Y = q11EdgeS003G016082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G016082P02U = N3.frac (148145120926130082389) (79343669753721805000) := rfl
  have hBridge2 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4468929561250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (148145120926130082389 : Int) * 15868733950744361 * (22344647806250000000 : Int) = (148145120926130082389 : Int) * 79343669753721805000 * (4468929561250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G016082P02U / q11EdgeS003G016082Y) = N3.frac (148145120926130082389) (22344647806250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G016082P02AtanArgument = N3.frac (148145120926130082389) (22344647806250000000) := rfl
  have hInt10 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (148145120926130082389 : Int) * 22344647806250000000 = (148145120926130082389 : Int) * 22344647806250000000 := rfl
  have hBridge13 : (q11EdgeS003G016082P02U / q11EdgeS003G016082Y) = q11EdgeS003G016082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G016082P02LogK : Int := 2
def q11EdgeS003G016082P02LogDown : Rat := ((980074885347 : Rat) / 1099511627776)
def q11EdgeS003G016082P02LogUp : Rat := ((245018721337 : Rat) / 274877906944)
def q11EdgeS003G016082P02LogY : Rat := ((-119436742429 : Rat) / 2079586513123)
theorem q11EdgeS003G016082P02LogK_exact : logRed q11EdgeS003G016082P02LogArgument = q11EdgeS003G016082P02LogK := by
  have hBridge1 : q11EdgeS003G016082P02LogArgument = N3.frac (22446260139803058177512575365855927947321) (6295417929987668396101649332458025000000) := rfl
  have hInt2 : (6295417929987668396101649332458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (517803658878035172337290061016771627081 : Int) * 22446260139803058177512575365855927947321 + (-1846224628416526386979277132761434442545 : Int) * 6295417929987668396101649332458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G016082P02LogArgument.num = (22446260139803058177512575365855927947321 : Int) ∧ q11EdgeS003G016082P02LogArgument.den = (6295417929987668396101649332458025000000 : Nat) := N3.canonical hInt2 (517803658878035172337290061016771627081) (-1846224628416526386979277132761434442545) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 22446260139803058177512575365855927947321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (22446260139803058177512575365855927947321 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 22446260139803058177512575365855927947321 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6295417929987668396101649332458025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6295417929987668396101649332458025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6295417929987668396101649332458025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25181671719950673584406597329832100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22446260139803058177512575365855927947321 : Int) * 1 * (25181671719950673584406597329832100000000 : Int) = (22446260139803058177512575365855927947321 : Int) * 6295417929987668396101649332458025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G016082P02LogArgument / pow2z (2 : Int)) = N3.frac (22446260139803058177512575365855927947321) (25181671719950673584406597329832100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25181671719950673584406597329832100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25181671719950673584406597329832099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (22446260139803058177512575365855927947321 : Int) * 3 ≤ (4 : Int) * 25181671719950673584406597329832100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33387906460393519805088663221760616158037 rfl
  have hBridge42 : (q11EdgeS003G016082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25181671719950673584406597329832100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25181671719950673584406597329832099999999 rfl
  have hInt45 : (2 : Int) * 25181671719950673584406597329832100000000 ≤ (22446260139803058177512575365855927947321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16975436979507827363724531437903583841963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G016082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G016082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G016082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 22446260139803058177512575365855927947321 : Int) - (Nat.log2 6295417929987668396101649332458025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G016082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G016082P02LogDown_exact : rdn (q11EdgeS003G016082P02LogArgument / pow2z q11EdgeS003G016082P02LogK) = q11EdgeS003G016082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G016082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G016082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P02LogArgument = N3.frac (22446260139803058177512575365855927947321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25181671719950673584406597329832100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22446260139803058177512575365855927947321 : Int) * 1 * (25181671719950673584406597329832100000000 : Int) = (22446260139803058177512575365855927947321 : Int) * 6295417929987668396101649332458025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P02LogArgument / pow2z q11EdgeS003G016082P02LogK) = N3.frac (22446260139803058177512575365855927947321) (25181671719950673584406597329832100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25181671719950673584406597329832100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (980074885347 : Int) * 25181671719950673584406597329832100000000 ≤ (22446260139803058177512575365855927947321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21957119086962294156538318597644388388096 rfl
  have hInt18 : (22446260139803058177512575365855927947321 : Int) * 1099511627776 < ((980074885347 : Int)+1) * 25181671719950673584406597329832100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3224552632988379427868278732187711611903 rfl
  have hBridge19 : (rdn (q11EdgeS003G016082P02LogArgument / pow2z q11EdgeS003G016082P02LogK)) = N3.frac (980074885347) 1099511627776 := root129_rdn_cert (980074885347 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082P02LogDown = N3.frac (980074885347) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (980074885347 : Int) * 1099511627776 = (980074885347 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G016082P02LogArgument / pow2z q11EdgeS003G016082P02LogK)) = q11EdgeS003G016082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082P02LogUp_exact : rup (q11EdgeS003G016082P02LogArgument / pow2z q11EdgeS003G016082P02LogK) = q11EdgeS003G016082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G016082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G016082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P02LogArgument = N3.frac (22446260139803058177512575365855927947321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25181671719950673584406597329832100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22446260139803058177512575365855927947321 : Int) * 1 * (25181671719950673584406597329832100000000 : Int) = (22446260139803058177512575365855927947321 : Int) * 6295417929987668396101649332458025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P02LogArgument / pow2z q11EdgeS003G016082P02LogK) = N3.frac (22446260139803058177512575365855927947321) (25181671719950673584406597329832100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25181671719950673584406597329832100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((980074885348 : Int)-1) * 25181671719950673584406597329832100000000 < (22446260139803058177512575365855927947321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21957119086962294156538318597644388388095 rfl
  have hInt18 : (22446260139803058177512575365855927947321 : Int) * 1099511627776 ≤ (980074885348 : Int) * 25181671719950673584406597329832100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3224552632988379427868278732187711611904 rfl
  have hBridge19 : (rup (q11EdgeS003G016082P02LogArgument / pow2z q11EdgeS003G016082P02LogK)) = N3.frac (980074885348) 1099511627776 := root129_rup_cert (980074885348 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082P02LogUp = N3.frac (245018721337) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (980074885348 : Int) * 274877906944 = (245018721337 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G016082P02LogArgument / pow2z q11EdgeS003G016082P02LogK)) = q11EdgeS003G016082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082P02LogY_exact : logCoordinate q11EdgeS003G016082P02LogDown = q11EdgeS003G016082P02LogY := by
  have hBridge1 : q11EdgeS003G016082P02LogDown = N3.frac (980074885347) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((980074885347 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-119436742429 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G016082P02LogDown - (1 : Rat)) = N3.frac (-119436742429) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((980074885347 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2079586513123 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G016082P02LogDown + (1 : Rat)) = N3.frac (2079586513123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-119436742429 : Int) * 1099511627776 * (2079586513123 : Int) = (-119436742429 : Int) * 1099511627776 * (2079586513123 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G016082P02LogDown - (1 : Rat)) / (q11EdgeS003G016082P02LogDown + (1 : Rat))) = N3.frac (-119436742429) (2079586513123) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G016082P02LogDown = ((q11EdgeS003G016082P02LogDown - (1 : Rat)) / (q11EdgeS003G016082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G016082P02LogDown = N3.frac (-119436742429) (2079586513123) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G016082P02LogY = N3.frac (-119436742429) (2079586513123) := rfl
  have hInt23 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-119436742429 : Int) * 2079586513123 = (-119436742429 : Int) * 2079586513123 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G016082P02LogDown = q11EdgeS003G016082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G016082P02LogH0 : Rat := ((749640976529391619716155162628657397128439628423446385837124055640486808861954111620123200595526418668059665922126888829175636 : Rat) / 748816009710228273602448938430110238535861513931110561497713388873838028247074890114389904315448730096944681246833914876741255)
def q11EdgeS003G016082P02LogH1 : Rat := ((57830983975902444205919526481121870783671476809621402639558155112219670873975071429523741037103824741 : Rat) / 173149458077364554843506550406638747743261476798373610337303867154594046789827495691385353546045686095)
def q11EdgeS003G016082P02LogH2 : Rat := ((8026418717114876205102761192314472574096414101241815565500191516173821131936 : Rat) / 40037518487467657559700830740011291276769163001713059211090851919287314116055)
def q11EdgeS003G016082P02LogH3 : Rat := ((265192289245096200392575025063627860260677972603945 : Rat) / 1851582909278387724312249517799932923246224415093459)
def q11EdgeS003G016082P02LogH4 : Rat := ((47699866940172313562724788 : Rat) / 428143326490744667670099771)
def q11EdgeS003G016082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082P02LogP1 : Rat := ((14265135442051288820041 : Rat) / 4324680065563077451213129)
def q11EdgeS003G016082P02LogP2 : Rat := ((203494089180067819293093088529305198083241681 : Rat) / 18702857669478663881941914321211443669153781970641)
def q11EdgeS003G016082P02LogP3 : Rat := ((2902870743810531140680917306612533996063921785544015242714719328921 : Rat) / 80883875732257894060001678262649073286402349498410220628466367513711745689)
def q11EdgeS003G016082P02LogP4 : Rat := ((41409844331225394722953623629904649690622991835918972176629441387141568894044853455705761 : Rat) / 349796885004776878471730404861896460087396922824997192600613873039583932908742415538152229385950881)
def q11EdgeS003G016082P02LogP5 : Rat := ((590717038019190027606675550632236268836643400662615887590497988796199670987171443107081498250153271740575956201 : Rat) / 1512759615576218734550401895818404522294669725113354669692350280553208137872878565887656372354441878983726628781482656316649)
def q11EdgeS003G016082P02LogP6 : Rat := ((8426658555271106318803064625549279710546093232873444082302576008821323377956779199547079326835855791495219869850894546897284587024241 : Rat) / 6542201353471337478026459901961290750872593598911190842429006038618616123224505669150078265220737746620381327630270388756881420687241384839810084721)
theorem q11EdgeS003G016082P02LogH6_exact : hsum (q11EdgeS003G016082P02LogY ^ 2) 6 0 = q11EdgeS003G016082P02LogH6 := by
  have hBridge1 : q11EdgeS003G016082P02LogY = N3.frac (-119436742429) (2079586513123) := rfl
  have hInt2 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-119436742429 : Int) * (-119436742429 : Int) * (4324680065563077451213129 : Int) = (14265135442051288820041 : Int) * 2079586513123 * 2079586513123 := rfl
  have hBridge6 : (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) = N3.frac (14265135442051288820041) (4324680065563077451213129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P02LogY ^ 2) = (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) := pow_two q11EdgeS003G016082P02LogY
  have hBridge8 : (q11EdgeS003G016082P02LogY ^ 2) = N3.frac (14265135442051288820041) (4324680065563077451213129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G016082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G016082P02LogH5_exact : hsum (q11EdgeS003G016082P02LogY ^ 2) 5 1 = q11EdgeS003G016082P02LogH5 := by
  have hBridge1 : q11EdgeS003G016082P02LogY = N3.frac (-119436742429) (2079586513123) := rfl
  have hInt2 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-119436742429 : Int) * (-119436742429 : Int) * (4324680065563077451213129 : Int) = (14265135442051288820041 : Int) * 2079586513123 * 2079586513123 := rfl
  have hBridge6 : (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) = N3.frac (14265135442051288820041) (4324680065563077451213129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P02LogY ^ 2) = (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) := pow_two q11EdgeS003G016082P02LogY
  have hBridge8 : (q11EdgeS003G016082P02LogY ^ 2) = N3.frac (14265135442051288820041) (4324680065563077451213129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14265135442051288820041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4324680065563077451213129 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G016082P02LogY ^ 2) * q11EdgeS003G016082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082P02LogY ^ 2) * q11EdgeS003G016082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082P02LogY ^ 2) * q11EdgeS003G016082P02LogH6)) = q11EdgeS003G016082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P02LogY ^ 2) 5 0 q11EdgeS003G016082P02LogH6 q11EdgeS003G016082P02LogH5 q11EdgeS003G016082P02LogH6_exact hBridge32
theorem q11EdgeS003G016082P02LogH4_exact : hsum (q11EdgeS003G016082P02LogY ^ 2) 4 2 = q11EdgeS003G016082P02LogH4 := by
  have hBridge1 : q11EdgeS003G016082P02LogY = N3.frac (-119436742429) (2079586513123) := rfl
  have hInt2 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-119436742429 : Int) * (-119436742429 : Int) * (4324680065563077451213129 : Int) = (14265135442051288820041 : Int) * 2079586513123 * 2079586513123 := rfl
  have hBridge6 : (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) = N3.frac (14265135442051288820041) (4324680065563077451213129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P02LogY ^ 2) = (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) := pow_two q11EdgeS003G016082P02LogY
  have hBridge8 : (q11EdgeS003G016082P02LogY ^ 2) = N3.frac (14265135442051288820041) (4324680065563077451213129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P02LogH4 = N3.frac (47699866940172313562724788) (428143326490744667670099771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47571480721193851963344419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14265135442051288820041 : Int) * (1 : Int) * (47571480721193851963344419 : Int) = (14265135442051288820041 : Int) * 4324680065563077451213129 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G016082P02LogY ^ 2) * q11EdgeS003G016082P02LogH5) = N3.frac (14265135442051288820041) (47571480721193851963344419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47571480721193851963344419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (428143326490744667670099771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47571480721193851963344419 + (14265135442051288820041 : Int) * 9) * (428143326490744667670099771 : Int) = (47699866940172313562724788 : Int) * 9 * 47571480721193851963344419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082P02LogY ^ 2) * q11EdgeS003G016082P02LogH5)) = N3.frac (47699866940172313562724788) (428143326490744667670099771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (428143326490744667670099771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (428143326490744667670099771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47699866940172313562724788 : Int) * 428143326490744667670099771 = (47699866940172313562724788 : Int) * 428143326490744667670099771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082P02LogY ^ 2) * q11EdgeS003G016082P02LogH5)) = q11EdgeS003G016082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P02LogY ^ 2) 4 1 q11EdgeS003G016082P02LogH5 q11EdgeS003G016082P02LogH4 q11EdgeS003G016082P02LogH5_exact hBridge32
theorem q11EdgeS003G016082P02LogH3_exact : hsum (q11EdgeS003G016082P02LogY ^ 2) 3 3 = q11EdgeS003G016082P02LogH3 := by
  have hBridge1 : q11EdgeS003G016082P02LogY = N3.frac (-119436742429) (2079586513123) := rfl
  have hInt2 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-119436742429 : Int) * (-119436742429 : Int) * (4324680065563077451213129 : Int) = (14265135442051288820041 : Int) * 2079586513123 * 2079586513123 := rfl
  have hBridge6 : (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) = N3.frac (14265135442051288820041) (4324680065563077451213129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P02LogY ^ 2) = (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) := pow_two q11EdgeS003G016082P02LogY
  have hBridge8 : (q11EdgeS003G016082P02LogY ^ 2) = N3.frac (14265135442051288820041) (4324680065563077451213129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P02LogH3 = N3.frac (265192289245096200392575025063627860260677972603945) (1851582909278387724312249517799932923246224415093459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P02LogH4 = N3.frac (47699866940172313562724788) (428143326490744667670099771) := rfl
  have hInt19 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (428143326490744667670099771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1851582909278387724312249517799932923246224415093459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14265135442051288820041 : Int) * (47699866940172313562724788 : Int) * (1851582909278387724312249517799932923246224415093459 : Int) = (680445062469382633682236806494585511217341876308 : Int) * 4324680065563077451213129 * 428143326490744667670099771 := rfl
  have hBridge23 : ((q11EdgeS003G016082P02LogY ^ 2) * q11EdgeS003G016082P02LogH4) = N3.frac (680445062469382633682236806494585511217341876308) (1851582909278387724312249517799932923246224415093459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1851582909278387724312249517799932923246224415093459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1851582909278387724312249517799932923246224415093459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1851582909278387724312249517799932923246224415093459 + (680445062469382633682236806494585511217341876308 : Int) * 7) * (1851582909278387724312249517799932923246224415093459 : Int) = (265192289245096200392575025063627860260677972603945 : Int) * 7 * 1851582909278387724312249517799932923246224415093459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082P02LogY ^ 2) * q11EdgeS003G016082P02LogH4)) = N3.frac (265192289245096200392575025063627860260677972603945) (1851582909278387724312249517799932923246224415093459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1851582909278387724312249517799932923246224415093459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1851582909278387724312249517799932923246224415093459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (265192289245096200392575025063627860260677972603945 : Int) * 1851582909278387724312249517799932923246224415093459 = (265192289245096200392575025063627860260677972603945 : Int) * 1851582909278387724312249517799932923246224415093459 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082P02LogY ^ 2) * q11EdgeS003G016082P02LogH4)) = q11EdgeS003G016082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P02LogY ^ 2) 3 2 q11EdgeS003G016082P02LogH4 q11EdgeS003G016082P02LogH3 q11EdgeS003G016082P02LogH4_exact hBridge32
theorem q11EdgeS003G016082P02LogH2_exact : hsum (q11EdgeS003G016082P02LogY ^ 2) 2 4 = q11EdgeS003G016082P02LogH2 := by
  have hBridge1 : q11EdgeS003G016082P02LogY = N3.frac (-119436742429) (2079586513123) := rfl
  have hInt2 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-119436742429 : Int) * (-119436742429 : Int) * (4324680065563077451213129 : Int) = (14265135442051288820041 : Int) * 2079586513123 * 2079586513123 := rfl
  have hBridge6 : (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) = N3.frac (14265135442051288820041) (4324680065563077451213129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P02LogY ^ 2) = (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) := pow_two q11EdgeS003G016082P02LogY
  have hBridge8 : (q11EdgeS003G016082P02LogY ^ 2) = N3.frac (14265135442051288820041) (4324680065563077451213129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P02LogH2 = N3.frac (8026418717114876205102761192314472574096414101241815565500191516173821131936) (40037518487467657559700830740011291276769163001713059211090851919287314116055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P02LogH3 = N3.frac (265192289245096200392575025063627860260677972603945) (1851582909278387724312249517799932923246224415093459) := rfl
  have hInt19 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1851582909278387724312249517799932923246224415093459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8007503697493531511940166148002258255353832600342611842218170383857462823211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14265135442051288820041 : Int) * (265192289245096200392575025063627860260677972603945 : Int) * (8007503697493531511940166148002258255353832600342611842218170383857462823211 : Int) = (3783003924268938632519008862442863748516300179840744656404226463271661745 : Int) * 4324680065563077451213129 * 1851582909278387724312249517799932923246224415093459 := rfl
  have hBridge23 : ((q11EdgeS003G016082P02LogY ^ 2) * q11EdgeS003G016082P02LogH3) = N3.frac (3783003924268938632519008862442863748516300179840744656404226463271661745) (8007503697493531511940166148002258255353832600342611842218170383857462823211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8007503697493531511940166148002258255353832600342611842218170383857462823211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40037518487467657559700830740011291276769163001713059211090851919287314116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8007503697493531511940166148002258255353832600342611842218170383857462823211 + (3783003924268938632519008862442863748516300179840744656404226463271661745 : Int) * 5) * (40037518487467657559700830740011291276769163001713059211090851919287314116055 : Int) = (8026418717114876205102761192314472574096414101241815565500191516173821131936 : Int) * 5 * 8007503697493531511940166148002258255353832600342611842218170383857462823211 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082P02LogY ^ 2) * q11EdgeS003G016082P02LogH3)) = N3.frac (8026418717114876205102761192314472574096414101241815565500191516173821131936) (40037518487467657559700830740011291276769163001713059211090851919287314116055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40037518487467657559700830740011291276769163001713059211090851919287314116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40037518487467657559700830740011291276769163001713059211090851919287314116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8026418717114876205102761192314472574096414101241815565500191516173821131936 : Int) * 40037518487467657559700830740011291276769163001713059211090851919287314116055 = (8026418717114876205102761192314472574096414101241815565500191516173821131936 : Int) * 40037518487467657559700830740011291276769163001713059211090851919287314116055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082P02LogY ^ 2) * q11EdgeS003G016082P02LogH3)) = q11EdgeS003G016082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P02LogY ^ 2) 2 3 q11EdgeS003G016082P02LogH3 q11EdgeS003G016082P02LogH2 q11EdgeS003G016082P02LogH3_exact hBridge32
theorem q11EdgeS003G016082P02LogH1_exact : hsum (q11EdgeS003G016082P02LogY ^ 2) 1 5 = q11EdgeS003G016082P02LogH1 := by
  have hBridge1 : q11EdgeS003G016082P02LogY = N3.frac (-119436742429) (2079586513123) := rfl
  have hInt2 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-119436742429 : Int) * (-119436742429 : Int) * (4324680065563077451213129 : Int) = (14265135442051288820041 : Int) * 2079586513123 * 2079586513123 := rfl
  have hBridge6 : (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) = N3.frac (14265135442051288820041) (4324680065563077451213129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P02LogY ^ 2) = (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) := pow_two q11EdgeS003G016082P02LogY
  have hBridge8 : (q11EdgeS003G016082P02LogY ^ 2) = N3.frac (14265135442051288820041) (4324680065563077451213129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P02LogH1 = N3.frac (57830983975902444205919526481121870783671476809621402639558155112219670873975071429523741037103824741) (173149458077364554843506550406638747743261476798373610337303867154594046789827495691385353546045686095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P02LogH2 = N3.frac (8026418717114876205102761192314472574096414101241815565500191516173821131936) (40037518487467657559700830740011291276769163001713059211090851919287314116055) := rfl
  have hInt19 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40037518487467657559700830740011291276769163001713059211090851919287314116055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (173149458077364554843506550406638747743261476798373610337303867154594046789827495691385353546045686095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14265135442051288820041 : Int) * (8026418717114876205102761192314472574096414101241815565500191516173821131936 : Int) * (173149458077364554843506550406638747743261476798373610337303867154594046789827495691385353546045686095 : Int) = (114497950114259258084009678908954869250984543496865860456866060688321944032572865728623188421929376 : Int) * 4324680065563077451213129 * 40037518487467657559700830740011291276769163001713059211090851919287314116055 := rfl
  have hBridge23 : ((q11EdgeS003G016082P02LogY ^ 2) * q11EdgeS003G016082P02LogH2) = N3.frac (114497950114259258084009678908954869250984543496865860456866060688321944032572865728623188421929376) (173149458077364554843506550406638747743261476798373610337303867154594046789827495691385353546045686095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (173149458077364554843506550406638747743261476798373610337303867154594046789827495691385353546045686095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (173149458077364554843506550406638747743261476798373610337303867154594046789827495691385353546045686095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 173149458077364554843506550406638747743261476798373610337303867154594046789827495691385353546045686095 + (114497950114259258084009678908954869250984543496865860456866060688321944032572865728623188421929376 : Int) * 3) * (173149458077364554843506550406638747743261476798373610337303867154594046789827495691385353546045686095 : Int) = (57830983975902444205919526481121870783671476809621402639558155112219670873975071429523741037103824741 : Int) * 3 * 173149458077364554843506550406638747743261476798373610337303867154594046789827495691385353546045686095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082P02LogY ^ 2) * q11EdgeS003G016082P02LogH2)) = N3.frac (57830983975902444205919526481121870783671476809621402639558155112219670873975071429523741037103824741) (173149458077364554843506550406638747743261476798373610337303867154594046789827495691385353546045686095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (173149458077364554843506550406638747743261476798373610337303867154594046789827495691385353546045686095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (173149458077364554843506550406638747743261476798373610337303867154594046789827495691385353546045686095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57830983975902444205919526481121870783671476809621402639558155112219670873975071429523741037103824741 : Int) * 173149458077364554843506550406638747743261476798373610337303867154594046789827495691385353546045686095 = (57830983975902444205919526481121870783671476809621402639558155112219670873975071429523741037103824741 : Int) * 173149458077364554843506550406638747743261476798373610337303867154594046789827495691385353546045686095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082P02LogY ^ 2) * q11EdgeS003G016082P02LogH2)) = q11EdgeS003G016082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P02LogY ^ 2) 1 4 q11EdgeS003G016082P02LogH2 q11EdgeS003G016082P02LogH1 q11EdgeS003G016082P02LogH2_exact hBridge32
theorem q11EdgeS003G016082P02LogH0_exact : hsum (q11EdgeS003G016082P02LogY ^ 2) 0 6 = q11EdgeS003G016082P02LogH0 := by
  have hBridge1 : q11EdgeS003G016082P02LogY = N3.frac (-119436742429) (2079586513123) := rfl
  have hInt2 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-119436742429 : Int) * (-119436742429 : Int) * (4324680065563077451213129 : Int) = (14265135442051288820041 : Int) * 2079586513123 * 2079586513123 := rfl
  have hBridge6 : (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) = N3.frac (14265135442051288820041) (4324680065563077451213129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P02LogY ^ 2) = (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) := pow_two q11EdgeS003G016082P02LogY
  have hBridge8 : (q11EdgeS003G016082P02LogY ^ 2) = N3.frac (14265135442051288820041) (4324680065563077451213129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P02LogH0 = N3.frac (749640976529391619716155162628657397128439628423446385837124055640486808861954111620123200595526418668059665922126888829175636) (748816009710228273602448938430110238535861513931110561497713388873838028247074890114389904315448730096944681246833914876741255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P02LogH1 = N3.frac (57830983975902444205919526481121870783671476809621402639558155112219670873975071429523741037103824741) (173149458077364554843506550406638747743261476798373610337303867154594046789827495691385353546045686095) := rfl
  have hInt19 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (173149458077364554843506550406638747743261476798373610337303867154594046789827495691385353546045686095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (748816009710228273602448938430110238535861513931110561497713388873838028247074890114389904315448730096944681246833914876741255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14265135442051288820041 : Int) * (57830983975902444205919526481121870783671476809621402639558155112219670873975071429523741037103824741 : Int) * (748816009710228273602448938430110238535861513931110561497713388873838028247074890114389904315448730096944681246833914876741255 : Int) = (824966819163346113706224198547158592578114492335824339410666766648780614879221505733296280077688571114984675292973952434381 : Int) * 4324680065563077451213129 * 173149458077364554843506550406638747743261476798373610337303867154594046789827495691385353546045686095 := rfl
  have hBridge23 : ((q11EdgeS003G016082P02LogY ^ 2) * q11EdgeS003G016082P02LogH1) = N3.frac (824966819163346113706224198547158592578114492335824339410666766648780614879221505733296280077688571114984675292973952434381) (748816009710228273602448938430110238535861513931110561497713388873838028247074890114389904315448730096944681246833914876741255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (748816009710228273602448938430110238535861513931110561497713388873838028247074890114389904315448730096944681246833914876741255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (748816009710228273602448938430110238535861513931110561497713388873838028247074890114389904315448730096944681246833914876741255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 748816009710228273602448938430110238535861513931110561497713388873838028247074890114389904315448730096944681246833914876741255 + (824966819163346113706224198547158592578114492335824339410666766648780614879221505733296280077688571114984675292973952434381 : Int) * 1) * (748816009710228273602448938430110238535861513931110561497713388873838028247074890114389904315448730096944681246833914876741255 : Int) = (749640976529391619716155162628657397128439628423446385837124055640486808861954111620123200595526418668059665922126888829175636 : Int) * 1 * 748816009710228273602448938430110238535861513931110561497713388873838028247074890114389904315448730096944681246833914876741255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082P02LogY ^ 2) * q11EdgeS003G016082P02LogH1)) = N3.frac (749640976529391619716155162628657397128439628423446385837124055640486808861954111620123200595526418668059665922126888829175636) (748816009710228273602448938430110238535861513931110561497713388873838028247074890114389904315448730096944681246833914876741255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (748816009710228273602448938430110238535861513931110561497713388873838028247074890114389904315448730096944681246833914876741255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (748816009710228273602448938430110238535861513931110561497713388873838028247074890114389904315448730096944681246833914876741255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (749640976529391619716155162628657397128439628423446385837124055640486808861954111620123200595526418668059665922126888829175636 : Int) * 748816009710228273602448938430110238535861513931110561497713388873838028247074890114389904315448730096944681246833914876741255 = (749640976529391619716155162628657397128439628423446385837124055640486808861954111620123200595526418668059665922126888829175636 : Int) * 748816009710228273602448938430110238535861513931110561497713388873838028247074890114389904315448730096944681246833914876741255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082P02LogY ^ 2) * q11EdgeS003G016082P02LogH1)) = q11EdgeS003G016082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P02LogY ^ 2) 0 5 q11EdgeS003G016082P02LogH1 q11EdgeS003G016082P02LogH0 q11EdgeS003G016082P02LogH1_exact hBridge32
theorem q11EdgeS003G016082P02LogP0_exact : (q11EdgeS003G016082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G016082P02LogP0 := by
  have hBridge1 : q11EdgeS003G016082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G016082P02LogP1_exact : (q11EdgeS003G016082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G016082P02LogP1 := by
  have hBridge1 : q11EdgeS003G016082P02LogP1 = N3.frac (14265135442051288820041) (4324680065563077451213129) := rfl
  have hBridge2 : q11EdgeS003G016082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082P02LogY = N3.frac (-119436742429) (2079586513123) := rfl
  have hInt4 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-119436742429 : Int) * (-119436742429 : Int) * (4324680065563077451213129 : Int) = (14265135442051288820041 : Int) * 2079586513123 * 2079586513123 := rfl
  have hBridge8 : (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) = N3.frac (14265135442051288820041) (4324680065563077451213129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P02LogY ^ 2) = (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) := pow_two q11EdgeS003G016082P02LogY
  have hBridge10 : (q11EdgeS003G016082P02LogY ^ 2) = N3.frac (14265135442051288820041) (4324680065563077451213129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14265135442051288820041 : Int) * (4324680065563077451213129 : Int) = (14265135442051288820041 : Int) * 1 * 4324680065563077451213129 := rfl
  have hBridge15 : (q11EdgeS003G016082P02LogP0 * (q11EdgeS003G016082P02LogY ^ 2)) = N3.frac (14265135442051288820041) (4324680065563077451213129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14265135442051288820041 : Int) * 4324680065563077451213129 = (14265135442051288820041 : Int) * 4324680065563077451213129 := rfl
  have hBridge19 : (q11EdgeS003G016082P02LogP0 * (q11EdgeS003G016082P02LogY ^ 2)) = q11EdgeS003G016082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P02LogY ^ 2) 0 q11EdgeS003G016082P02LogP0 q11EdgeS003G016082P02LogP1 q11EdgeS003G016082P02LogP0_exact hBridge19
theorem q11EdgeS003G016082P02LogP2_exact : (q11EdgeS003G016082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G016082P02LogP2 := by
  have hBridge1 : q11EdgeS003G016082P02LogP2 = N3.frac (203494089180067819293093088529305198083241681) (18702857669478663881941914321211443669153781970641) := rfl
  have hBridge2 : q11EdgeS003G016082P02LogP1 = N3.frac (14265135442051288820041) (4324680065563077451213129) := rfl
  have hBridge3 : q11EdgeS003G016082P02LogY = N3.frac (-119436742429) (2079586513123) := rfl
  have hInt4 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-119436742429 : Int) * (-119436742429 : Int) * (4324680065563077451213129 : Int) = (14265135442051288820041 : Int) * 2079586513123 * 2079586513123 := rfl
  have hBridge8 : (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) = N3.frac (14265135442051288820041) (4324680065563077451213129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P02LogY ^ 2) = (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) := pow_two q11EdgeS003G016082P02LogY
  have hBridge10 : (q11EdgeS003G016082P02LogY ^ 2) = N3.frac (14265135442051288820041) (4324680065563077451213129) := hBridge9.trans hBridge8
  have hInt11 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18702857669478663881941914321211443669153781970641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14265135442051288820041 : Int) * (14265135442051288820041 : Int) * (18702857669478663881941914321211443669153781970641 : Int) = (203494089180067819293093088529305198083241681 : Int) * 4324680065563077451213129 * 4324680065563077451213129 := rfl
  have hBridge15 : (q11EdgeS003G016082P02LogP1 * (q11EdgeS003G016082P02LogY ^ 2)) = N3.frac (203494089180067819293093088529305198083241681) (18702857669478663881941914321211443669153781970641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18702857669478663881941914321211443669153781970641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18702857669478663881941914321211443669153781970641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (203494089180067819293093088529305198083241681 : Int) * 18702857669478663881941914321211443669153781970641 = (203494089180067819293093088529305198083241681 : Int) * 18702857669478663881941914321211443669153781970641 := rfl
  have hBridge19 : (q11EdgeS003G016082P02LogP1 * (q11EdgeS003G016082P02LogY ^ 2)) = q11EdgeS003G016082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P02LogY ^ 2) 1 q11EdgeS003G016082P02LogP1 q11EdgeS003G016082P02LogP2 q11EdgeS003G016082P02LogP1_exact hBridge19
theorem q11EdgeS003G016082P02LogP3_exact : (q11EdgeS003G016082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G016082P02LogP3 := by
  have hBridge1 : q11EdgeS003G016082P02LogP3 = N3.frac (2902870743810531140680917306612533996063921785544015242714719328921) (80883875732257894060001678262649073286402349498410220628466367513711745689) := rfl
  have hBridge2 : q11EdgeS003G016082P02LogP2 = N3.frac (203494089180067819293093088529305198083241681) (18702857669478663881941914321211443669153781970641) := rfl
  have hBridge3 : q11EdgeS003G016082P02LogY = N3.frac (-119436742429) (2079586513123) := rfl
  have hInt4 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-119436742429 : Int) * (-119436742429 : Int) * (4324680065563077451213129 : Int) = (14265135442051288820041 : Int) * 2079586513123 * 2079586513123 := rfl
  have hBridge8 : (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) = N3.frac (14265135442051288820041) (4324680065563077451213129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P02LogY ^ 2) = (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) := pow_two q11EdgeS003G016082P02LogY
  have hBridge10 : (q11EdgeS003G016082P02LogY ^ 2) = N3.frac (14265135442051288820041) (4324680065563077451213129) := hBridge9.trans hBridge8
  have hInt11 : (18702857669478663881941914321211443669153781970641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80883875732257894060001678262649073286402349498410220628466367513711745689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (203494089180067819293093088529305198083241681 : Int) * (14265135442051288820041 : Int) * (80883875732257894060001678262649073286402349498410220628466367513711745689 : Int) = (2902870743810531140680917306612533996063921785544015242714719328921 : Int) * 18702857669478663881941914321211443669153781970641 * 4324680065563077451213129 := rfl
  have hBridge15 : (q11EdgeS003G016082P02LogP2 * (q11EdgeS003G016082P02LogY ^ 2)) = N3.frac (2902870743810531140680917306612533996063921785544015242714719328921) (80883875732257894060001678262649073286402349498410220628466367513711745689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80883875732257894060001678262649073286402349498410220628466367513711745689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80883875732257894060001678262649073286402349498410220628466367513711745689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2902870743810531140680917306612533996063921785544015242714719328921 : Int) * 80883875732257894060001678262649073286402349498410220628466367513711745689 = (2902870743810531140680917306612533996063921785544015242714719328921 : Int) * 80883875732257894060001678262649073286402349498410220628466367513711745689 := rfl
  have hBridge19 : (q11EdgeS003G016082P02LogP2 * (q11EdgeS003G016082P02LogY ^ 2)) = q11EdgeS003G016082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P02LogY ^ 2) 2 q11EdgeS003G016082P02LogP2 q11EdgeS003G016082P02LogP3 q11EdgeS003G016082P02LogP2_exact hBridge19
theorem q11EdgeS003G016082P02LogP4_exact : (q11EdgeS003G016082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G016082P02LogP4 := by
  have hBridge1 : q11EdgeS003G016082P02LogP4 = N3.frac (41409844331225394722953623629904649690622991835918972176629441387141568894044853455705761) (349796885004776878471730404861896460087396922824997192600613873039583932908742415538152229385950881) := rfl
  have hBridge2 : q11EdgeS003G016082P02LogP3 = N3.frac (2902870743810531140680917306612533996063921785544015242714719328921) (80883875732257894060001678262649073286402349498410220628466367513711745689) := rfl
  have hBridge3 : q11EdgeS003G016082P02LogY = N3.frac (-119436742429) (2079586513123) := rfl
  have hInt4 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-119436742429 : Int) * (-119436742429 : Int) * (4324680065563077451213129 : Int) = (14265135442051288820041 : Int) * 2079586513123 * 2079586513123 := rfl
  have hBridge8 : (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) = N3.frac (14265135442051288820041) (4324680065563077451213129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P02LogY ^ 2) = (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) := pow_two q11EdgeS003G016082P02LogY
  have hBridge10 : (q11EdgeS003G016082P02LogY ^ 2) = N3.frac (14265135442051288820041) (4324680065563077451213129) := hBridge9.trans hBridge8
  have hInt11 : (80883875732257894060001678262649073286402349498410220628466367513711745689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (349796885004776878471730404861896460087396922824997192600613873039583932908742415538152229385950881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2902870743810531140680917306612533996063921785544015242714719328921 : Int) * (14265135442051288820041 : Int) * (349796885004776878471730404861896460087396922824997192600613873039583932908742415538152229385950881 : Int) = (41409844331225394722953623629904649690622991835918972176629441387141568894044853455705761 : Int) * 80883875732257894060001678262649073286402349498410220628466367513711745689 * 4324680065563077451213129 := rfl
  have hBridge15 : (q11EdgeS003G016082P02LogP3 * (q11EdgeS003G016082P02LogY ^ 2)) = N3.frac (41409844331225394722953623629904649690622991835918972176629441387141568894044853455705761) (349796885004776878471730404861896460087396922824997192600613873039583932908742415538152229385950881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (349796885004776878471730404861896460087396922824997192600613873039583932908742415538152229385950881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (349796885004776878471730404861896460087396922824997192600613873039583932908742415538152229385950881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41409844331225394722953623629904649690622991835918972176629441387141568894044853455705761 : Int) * 349796885004776878471730404861896460087396922824997192600613873039583932908742415538152229385950881 = (41409844331225394722953623629904649690622991835918972176629441387141568894044853455705761 : Int) * 349796885004776878471730404861896460087396922824997192600613873039583932908742415538152229385950881 := rfl
  have hBridge19 : (q11EdgeS003G016082P02LogP3 * (q11EdgeS003G016082P02LogY ^ 2)) = q11EdgeS003G016082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P02LogY ^ 2) 3 q11EdgeS003G016082P02LogP3 q11EdgeS003G016082P02LogP4 q11EdgeS003G016082P02LogP3_exact hBridge19
theorem q11EdgeS003G016082P02LogP5_exact : (q11EdgeS003G016082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G016082P02LogP5 := by
  have hBridge1 : q11EdgeS003G016082P02LogP5 = N3.frac (590717038019190027606675550632236268836643400662615887590497988796199670987171443107081498250153271740575956201) (1512759615576218734550401895818404522294669725113354669692350280553208137872878565887656372354441878983726628781482656316649) := rfl
  have hBridge2 : q11EdgeS003G016082P02LogP4 = N3.frac (41409844331225394722953623629904649690622991835918972176629441387141568894044853455705761) (349796885004776878471730404861896460087396922824997192600613873039583932908742415538152229385950881) := rfl
  have hBridge3 : q11EdgeS003G016082P02LogY = N3.frac (-119436742429) (2079586513123) := rfl
  have hInt4 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-119436742429 : Int) * (-119436742429 : Int) * (4324680065563077451213129 : Int) = (14265135442051288820041 : Int) * 2079586513123 * 2079586513123 := rfl
  have hBridge8 : (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) = N3.frac (14265135442051288820041) (4324680065563077451213129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P02LogY ^ 2) = (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) := pow_two q11EdgeS003G016082P02LogY
  have hBridge10 : (q11EdgeS003G016082P02LogY ^ 2) = N3.frac (14265135442051288820041) (4324680065563077451213129) := hBridge9.trans hBridge8
  have hInt11 : (349796885004776878471730404861896460087396922824997192600613873039583932908742415538152229385950881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1512759615576218734550401895818404522294669725113354669692350280553208137872878565887656372354441878983726628781482656316649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41409844331225394722953623629904649690622991835918972176629441387141568894044853455705761 : Int) * (14265135442051288820041 : Int) * (1512759615576218734550401895818404522294669725113354669692350280553208137872878565887656372354441878983726628781482656316649 : Int) = (590717038019190027606675550632236268836643400662615887590497988796199670987171443107081498250153271740575956201 : Int) * 349796885004776878471730404861896460087396922824997192600613873039583932908742415538152229385950881 * 4324680065563077451213129 := rfl
  have hBridge15 : (q11EdgeS003G016082P02LogP4 * (q11EdgeS003G016082P02LogY ^ 2)) = N3.frac (590717038019190027606675550632236268836643400662615887590497988796199670987171443107081498250153271740575956201) (1512759615576218734550401895818404522294669725113354669692350280553208137872878565887656372354441878983726628781482656316649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1512759615576218734550401895818404522294669725113354669692350280553208137872878565887656372354441878983726628781482656316649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1512759615576218734550401895818404522294669725113354669692350280553208137872878565887656372354441878983726628781482656316649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (590717038019190027606675550632236268836643400662615887590497988796199670987171443107081498250153271740575956201 : Int) * 1512759615576218734550401895818404522294669725113354669692350280553208137872878565887656372354441878983726628781482656316649 = (590717038019190027606675550632236268836643400662615887590497988796199670987171443107081498250153271740575956201 : Int) * 1512759615576218734550401895818404522294669725113354669692350280553208137872878565887656372354441878983726628781482656316649 := rfl
  have hBridge19 : (q11EdgeS003G016082P02LogP4 * (q11EdgeS003G016082P02LogY ^ 2)) = q11EdgeS003G016082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P02LogY ^ 2) 4 q11EdgeS003G016082P02LogP4 q11EdgeS003G016082P02LogP5 q11EdgeS003G016082P02LogP4_exact hBridge19
theorem q11EdgeS003G016082P02LogP6_exact : (q11EdgeS003G016082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G016082P02LogP6 := by
  have hBridge1 : q11EdgeS003G016082P02LogP6 = N3.frac (8426658555271106318803064625549279710546093232873444082302576008821323377956779199547079326835855791495219869850894546897284587024241) (6542201353471337478026459901961290750872593598911190842429006038618616123224505669150078265220737746620381327630270388756881420687241384839810084721) := rfl
  have hBridge2 : q11EdgeS003G016082P02LogP5 = N3.frac (590717038019190027606675550632236268836643400662615887590497988796199670987171443107081498250153271740575956201) (1512759615576218734550401895818404522294669725113354669692350280553208137872878565887656372354441878983726628781482656316649) := rfl
  have hBridge3 : q11EdgeS003G016082P02LogY = N3.frac (-119436742429) (2079586513123) := rfl
  have hInt4 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-119436742429 : Int) * (-119436742429 : Int) * (4324680065563077451213129 : Int) = (14265135442051288820041 : Int) * 2079586513123 * 2079586513123 := rfl
  have hBridge8 : (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) = N3.frac (14265135442051288820041) (4324680065563077451213129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P02LogY ^ 2) = (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) := pow_two q11EdgeS003G016082P02LogY
  have hBridge10 : (q11EdgeS003G016082P02LogY ^ 2) = N3.frac (14265135442051288820041) (4324680065563077451213129) := hBridge9.trans hBridge8
  have hInt11 : (1512759615576218734550401895818404522294669725113354669692350280553208137872878565887656372354441878983726628781482656316649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6542201353471337478026459901961290750872593598911190842429006038618616123224505669150078265220737746620381327630270388756881420687241384839810084721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (590717038019190027606675550632236268836643400662615887590497988796199670987171443107081498250153271740575956201 : Int) * (14265135442051288820041 : Int) * (6542201353471337478026459901961290750872593598911190842429006038618616123224505669150078265220737746620381327630270388756881420687241384839810084721 : Int) = (8426658555271106318803064625549279710546093232873444082302576008821323377956779199547079326835855791495219869850894546897284587024241 : Int) * 1512759615576218734550401895818404522294669725113354669692350280553208137872878565887656372354441878983726628781482656316649 * 4324680065563077451213129 := rfl
  have hBridge15 : (q11EdgeS003G016082P02LogP5 * (q11EdgeS003G016082P02LogY ^ 2)) = N3.frac (8426658555271106318803064625549279710546093232873444082302576008821323377956779199547079326835855791495219869850894546897284587024241) (6542201353471337478026459901961290750872593598911190842429006038618616123224505669150078265220737746620381327630270388756881420687241384839810084721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6542201353471337478026459901961290750872593598911190842429006038618616123224505669150078265220737746620381327630270388756881420687241384839810084721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6542201353471337478026459901961290750872593598911190842429006038618616123224505669150078265220737746620381327630270388756881420687241384839810084721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8426658555271106318803064625549279710546093232873444082302576008821323377956779199547079326835855791495219869850894546897284587024241 : Int) * 6542201353471337478026459901961290750872593598911190842429006038618616123224505669150078265220737746620381327630270388756881420687241384839810084721 = (8426658555271106318803064625549279710546093232873444082302576008821323377956779199547079326835855791495219869850894546897284587024241 : Int) * 6542201353471337478026459901961290750872593598911190842429006038618616123224505669150078265220737746620381327630270388756881420687241384839810084721 := rfl
  have hBridge19 : (q11EdgeS003G016082P02LogP5 * (q11EdgeS003G016082P02LogY ^ 2)) = q11EdgeS003G016082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P02LogY ^ 2) 5 q11EdgeS003G016082P02LogP5 q11EdgeS003G016082P02LogP6 q11EdgeS003G016082P02LogP5_exact hBridge19
def q11EdgeS003G016082P02LogPositive : QI := ⟨((1397811285271 : Rat) / 1099511627776), ((1397811285273 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G016082P02LogPositive_exact : logPos q11EdgeS003G016082P02LogArgument q11EdgeS003G016082P02LogK = q11EdgeS003G016082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G016082P02LogArgument q11EdgeS003G016082P02LogK q11EdgeS003G016082P02LogDown q11EdgeS003G016082P02LogUp q11EdgeS003G016082P02LogY q11EdgeS003G016082P02LogH0 q11EdgeS003G016082P02LogP6 q11EdgeS003G016082P02LogPositive
    q11EdgeS003G016082P02LogDown_exact q11EdgeS003G016082P02LogUp_exact q11EdgeS003G016082P02LogY_exact q11EdgeS003G016082P02LogH0_exact q11EdgeS003G016082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P02LogDown = N3.frac (980074885347) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G016082P02LogUp = N3.frac (245018721337) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G016082P02LogY = N3.frac (-119436742429) (2079586513123) := rfl
  have hBridge7 : q11EdgeS003G016082P02LogH0 = N3.frac (749640976529391619716155162628657397128439628423446385837124055640486808861954111620123200595526418668059665922126888829175636) (748816009710228273602448938430110238535861513931110561497713388873838028247074890114389904315448730096944681246833914876741255) := rfl
  have hBridge8 : q11EdgeS003G016082P02LogP6 = N3.frac (8426658555271106318803064625549279710546093232873444082302576008821323377956779199547079326835855791495219869850894546897284587024241) (6542201353471337478026459901961290750872593598911190842429006038618616123224505669150078265220737746620381327630270388756881420687241384839810084721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (980074885347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 980074885346 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G016082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2079586513123 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2079586513122 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-119436742429 : Int) * 1 < (0 : Int) * 2079586513123 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119436742428 rfl
  have hBridge16 : q11EdgeS003G016082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G016082P02LogY) = N3.frac (119436742429) (2079586513123) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-119436742429) (2079586513123))
  have hInt18 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748816009710228273602448938430110238535861513931110561497713388873838028247074890114389904315448730096944681246833914876741255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1557227674603972125129284813783525864589294030546810101016028442905776568920612050657232483721837634883383535429924029122021742818532989365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-119436742429 : Int) * (749640976529391619716155162628657397128439628423446385837124055640486808861954111620123200595526418668059665922126888829175636 : Int) * (1557227674603972125129284813783525864589294030546810101016028442905776568920612050657232483721837634883383535429924029122021742818532989365 : Int) = (-89534676227964981232109542249077560114915008130687633329719539379652687614217367847190170602774988276121859567944857992945367817334259844 : Int) * 2079586513123 * 748816009710228273602448938430110238535861513931110561497713388873838028247074890114389904315448730096944681246833914876741255 := rfl
  have hBridge22 : (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogH0) = N3.frac (-89534676227964981232109542249077560114915008130687633329719539379652687614217367847190170602774988276121859567944857992945367817334259844) (1557227674603972125129284813783525864589294030546810101016028442905776568920612050657232483721837634883383535429924029122021742818532989365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1557227674603972125129284813783525864589294030546810101016028442905776568920612050657232483721837634883383535429924029122021742818532989365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1557227674603972125129284813783525864589294030546810101016028442905776568920612050657232483721837634883383535429924029122021742818532989365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-89534676227964981232109542249077560114915008130687633329719539379652687614217367847190170602774988276121859567944857992945367817334259844 : Int) * (1557227674603972125129284813783525864589294030546810101016028442905776568920612050657232483721837634883383535429924029122021742818532989365 : Int) = (-179069352455929962464219084498155120229830016261375266659439078759305375228434735694380341205549976552243719135889715985890735634668519688 : Int) * 1 * 1557227674603972125129284813783525864589294030546810101016028442905776568920612050657232483721837634883383535429924029122021742818532989365 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogH0)) = N3.frac (-179069352455929962464219084498155120229830016261375266659439078759305375228434735694380341205549976552243719135889715985890735634668519688) (1557227674603972125129284813783525864589294030546810101016028442905776568920612050657232483721837634883383535429924029122021742818532989365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6542201353471337478026459901961290750872593598911190842429006038618616123224505669150078265220737746620381327630270388756881420687241384839810084721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13605073700814029917852234379051257061527527391983172973350545591525598983332117843813157130552942812403907082691251454300600696218562789832842408002475608293683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119436742429 : Int) * (8426658555271106318803064625549279710546093232873444082302576008821323377956779199547079326835855791495219869850894546897284587024241 : Int) * (13605073700814029917852234379051257061527527391983172973350545591525598983332117843813157130552942812403907082691251454300600696218562789832842408002475608293683 : Int) = (1006452647403044385664755989257570653434969412386925456412107048008787232175940053550729307018524815730602504380104194633011640339925907896221389 : Int) * 2079586513123 * 6542201353471337478026459901961290750872593598911190842429006038618616123224505669150078265220737746620381327630270388756881420687241384839810084721 := rfl
  have hBridge32 : ((-q11EdgeS003G016082P02LogY) * q11EdgeS003G016082P02LogP6) = N3.frac (1006452647403044385664755989257570653434969412386925456412107048008787232175940053550729307018524815730602504380104194633011640339925907896221389) (13605073700814029917852234379051257061527527391983172973350545591525598983332117843813157130552942812403907082691251454300600696218562789832842408002475608293683) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2079586513123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-119436742429 : Int) * (-119436742429 : Int) * (4324680065563077451213129 : Int) = (14265135442051288820041 : Int) * 2079586513123 * 2079586513123 := rfl
  have hBridge37 : (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) = N3.frac (14265135442051288820041) (4324680065563077451213129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G016082P02LogY ^ 2) = (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogY) := pow_two q11EdgeS003G016082P02LogY
  have hBridge39 : (q11EdgeS003G016082P02LogY ^ 2) = N3.frac (14265135442051288820041) (4324680065563077451213129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4324680065563077451213129 - (14265135442051288820041 : Int) * 1) * (4324680065563077451213129 : Int) = (4310414930121026162393088 : Int) * 1 * 4324680065563077451213129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G016082P02LogY ^ 2)) = N3.frac (4310414930121026162393088) (4324680065563077451213129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13605073700814029917852234379051257061527527391983172973350545591525598983332117843813157130552942812403907082691251454300600696218562789832842408002475608293683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4324680065563077451213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (13560196804465875908870158727209872655165204950562341214465787412836562864314123277215731857417072491419306842690245339356427281618014901070348712049059116875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4310414930121026162393088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1006452647403044385664755989257570653434969412386925456412107048008787232175940053550729307018524815730602504380104194633011640339925907896221389 : Int) * 4324680065563077451213129 * (13560196804465875908870158727209872655165204950562341214465787412836562864314123277215731857417072491419306842690245339356427281618014901070348712049059116875776 : Int) = (1006452647403044385664755989257570653434969412386925456412107048008787232175940053550729307018524815730602504380104194633011640339925907896221389 : Int) * 13605073700814029917852234379051257061527527391983172973350545591525598983332117843813157130552942812403907082691251454300600696218562789832842408002475608293683 * (4310414930121026162393088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G016082P02LogY) * q11EdgeS003G016082P02LogP6) / ((1 : Rat) - (q11EdgeS003G016082P02LogY ^ 2))) = N3.frac (1006452647403044385664755989257570653434969412386925456412107048008787232175940053550729307018524815730602504380104194633011640339925907896221389) (13560196804465875908870158727209872655165204950562341214465787412836562864314123277215731857417072491419306842690245339356427281618014901070348712049059116875776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (13560196804465875908870158727209872655165204950562341214465787412836562864314123277215731857417072491419306842690245339356427281618014901070348712049059116875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6780098402232937954435079363604936327582602475281170607232893706418281432157061638607865928708536245709653421345122669678213640809007450535174356024529558437888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1006452647403044385664755989257570653434969412386925456412107048008787232175940053550729307018524815730602504380104194633011640339925907896221389 : Int) * (6780098402232937954435079363604936327582602475281170607232893706418281432157061638607865928708536245709653421345122669678213640809007450535174356024529558437888 : Int) = (1006452647403044385664755989257570653434969412386925456412107048008787232175940053550729307018524815730602504380104194633011640339925907896221389 : Int) * 1 * 13560196804465875908870158727209872655165204950562341214465787412836562864314123277215731857417072491419306842690245339356427281618014901070348712049059116875776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G016082P02LogY) * q11EdgeS003G016082P02LogP6) / ((1 : Rat) - (q11EdgeS003G016082P02LogY ^ 2)))) = N3.frac (1006452647403044385664755989257570653434969412386925456412107048008787232175940053550729307018524815730602504380104194633011640339925907896221389) (6780098402232937954435079363604936327582602475281170607232893706418281432157061638607865928708536245709653421345122669678213640809007450535174356024529558437888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G016082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G016082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G016082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G016082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((245018721337 : Int) * 1099511627776 - (980074885347 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G016082P02LogUp - q11EdgeS003G016082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (980074885347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (980074885347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (980074885347 : Int) = (1 : Int) * 1099511627776 * (980074885347 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G016082P02LogUp - q11EdgeS003G016082P02LogDown) / q11EdgeS003G016082P02LogDown) = N3.frac (1) (980074885347) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1557227674603972125129284813783525864589294030546810101016028442905776568920612050657232483721837634883383535429924029122021742818532989365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6780098402232937954435079363604936327582602475281170607232893706418281432157061638607865928708536245709653421345122669678213640809007450535174356024529558437888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (124301804040937195831309788332757166005681045380154794465936384617668492922879463374477542026323164504676979391327248944100583414831803259811529860449708571361280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-179069352455929962464219084498155120229830016261375266659439078759305375228434735694380341205549976552243719135889715985890735634668519688 : Int) * 6780098402232937954435079363604936327582602475281170607232893706418281432157061638607865928708536245709653421345122669678213640809007450535174356024529558437888 - (1006452647403044385664755989257570653434969412386925456412107048008787232175940053550729307018524815730602504380104194633011640339925907896221389 : Int) * 1557227674603972125129284813783525864589294030546810101016028442905776568920612050657232483721837634883383535429924029122021742818532989365) * (124301804040937195831309788332757166005681045380154794465936384617668492922879463374477542026323164504676979391327248944100583414831803259811529860449708571361280 : Int) = (-14293763154687884262188647272995672055780260374433283648939091710433843840658422479781962123665186001165665678273121905816916673708183668673341869182768033005401 : Int) * 1557227674603972125129284813783525864589294030546810101016028442905776568920612050657232483721837634883383535429924029122021742818532989365 * 6780098402232937954435079363604936327582602475281170607232893706418281432157061638607865928708536245709653421345122669678213640809007450535174356024529558437888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082P02LogY) * q11EdgeS003G016082P02LogP6) / ((1 : Rat) - (q11EdgeS003G016082P02LogY ^ 2))))) = N3.frac (-14293763154687884262188647272995672055780260374433283648939091710433843840658422479781962123665186001165665678273121905816916673708183668673341869182768033005401) (124301804040937195831309788332757166005681045380154794465936384617668492922879463374477542026323164504676979391327248944100583414831803259811529860449708571361280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G016082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (124301804040937195831309788332757166005681045380154794465936384617668492922879463374477542026323164504676979391327248944100583414831803259811529860449708571361280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11854343799680442412501314957881657219474892175689200827211035215155457775390573823402170374519649935214708270199513334665354100688152624112275110287638528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-14293763154687884262188647272995672055780260374433283648939091710433843840658422479781962123665186001165665678273121905816916673708183668673341869182768033005401 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 124301804040937195831309788332757166005681045380154794465936384617668492922879463374477542026323164504676979391327248944100583414831803259811529860449708571361280) * (11854343799680442412501314957881657219474892175689200827211035215155457775390573823402170374519649935214708270199513334665354100688152624112275110287638528000000000000000000000 : Int) = (15070450483731554382568300420222621379491050390866239329963047023868591361120862921309514428112323847800685452325054336312581525764299485493604824636909740518922117223504820727 : Int) * 124301804040937195831309788332757166005681045380154794465936384617668492922879463374477542026323164504676979391327248944100583414831803259811529860449708571361280 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082P02LogY) * q11EdgeS003G016082P02LogP6) / ((1 : Rat) - (q11EdgeS003G016082P02LogY ^ 2))))) + ((q11EdgeS003G016082P02LogK : Rat) * L2.lo)) = N3.frac (15070450483731554382568300420222621379491050390866239329963047023868591361120862921309514428112323847800685452325054336312581525764299485493604824636909740518922117223504820727) (11854343799680442412501314957881657219474892175689200827211035215155457775390573823402170374519649935214708270199513334665354100688152624112275110287638528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1557227674603972125129284813783525864589294030546810101016028442905776568920612050657232483721837634883383535429924029122021742818532989365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6780098402232937954435079363604936327582602475281170607232893706418281432157061638607865928708536245709653421345122669678213640809007450535174356024529558437888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (372905412122811587493929364998271498017043136140464383397809153853005478768638390123432626078969493514030938173981746832301750244495409779434589581349125714083840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-179069352455929962464219084498155120229830016261375266659439078759305375228434735694380341205549976552243719135889715985890735634668519688 : Int) * 6780098402232937954435079363604936327582602475281170607232893706418281432157061638607865928708536245709653421345122669678213640809007450535174356024529558437888 + (1006452647403044385664755989257570653434969412386925456412107048008787232175940053550729307018524815730602504380104194633011640339925907896221389 : Int) * 1557227674603972125129284813783525864589294030546810101016028442905776568920612050657232483721837634883383535429924029122021742818532989365) * (372905412122811587493929364998271498017043136140464383397809153853005478768638390123432626078969493514030938173981746832301750244495409779434589581349125714083840 : Int) = (-42881289464063542076774727484104593044181962790527973100181912569501326190199986472750347017589667423273224997089635351175268209663141374739588215698435514663413 : Int) * 1557227674603972125129284813783525864589294030546810101016028442905776568920612050657232483721837634883383535429924029122021742818532989365 * 6780098402232937954435079363604936327582602475281170607232893706418281432157061638607865928708536245709653421345122669678213640809007450535174356024529558437888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P02LogY) * q11EdgeS003G016082P02LogP6) / ((1 : Rat) - (q11EdgeS003G016082P02LogY ^ 2))))) = N3.frac (-42881289464063542076774727484104593044181962790527973100181912569501326190199986472750347017589667423273224997089635351175268209663141374739588215698435514663413) (372905412122811587493929364998271498017043136140464383397809153853005478768638390123432626078969493514030938173981746832301750244495409779434589581349125714083840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (372905412122811587493929364998271498017043136140464383397809153853005478768638390123432626078969493514030938173981746832301750244495409779434589581349125714083840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (980074885347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (372905412122811587493929364998271498017043136140464383397809153853005478768638390123432626078969493514030938173981746832301750244495409779434589581349125714083840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-42881289464063542076774727484104593044181962790527973100181912569501326190199986472750347017589667423273224997089635351175268209663141374739588215698435514663413 : Int) * 980074885347 + (1 : Int) * 372905412122811587493929364998271498017043136140464383397809153853005478768638390123432626078969493514030938173981746832301750244495409779434589581349125714083840) * (372905412122811587493929364998271498017043136140464383397809153853005478768638390123432626078969493514030938173981746832301750244495409779434589581349125714083840 : Int) = (-42881289463683055424481027784669875288615331331713045891908756338049661206927532011708733149337148521316722525816611575403029645832036807056372738961309637640693 : Int) * 372905412122811587493929364998271498017043136140464383397809153853005478768638390123432626078969493514030938173981746832301750244495409779434589581349125714083840 * 980074885347 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P02LogY) * q11EdgeS003G016082P02LogP6) / ((1 : Rat) - (q11EdgeS003G016082P02LogY ^ 2))))) + ((q11EdgeS003G016082P02LogUp - q11EdgeS003G016082P02LogDown) / q11EdgeS003G016082P02LogDown)) = N3.frac (-42881289463683055424481027784669875288615331331713045891908756338049661206927532011708733149337148521316722525816611575403029645832036807056372738961309637640693) (372905412122811587493929364998271498017043136140464383397809153853005478768638390123432626078969493514030938173981746832301750244495409779434589581349125714083840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G016082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (372905412122811587493929364998271498017043136140464383397809153853005478768638390123432626078969493514030938173981746832301750244495409779434589581349125714083840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (35563031399041327237503944873644971658424676527067602481633105645466373326171721470206511123558949805644124810598540003996062302064457872336825330862915584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-42881289463683055424481027784669875288615331331713045891908756338049661206927532011708733149337148521316722525816611575403029645832036807056372738961309637640693 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 372905412122811587493929364998271498017043136140464383397809153853005478768638390123432626078969493514030938173981746832301750244495409779434589581349125714083840) * (35563031399041327237503944873644971658424676527067602481633105645466373326171721470206511123558949805644124810598540003996062302064457872336825330862915584000000000000000000000 : Int) = (45211351451230959740687262563860266411051706138722618217525726790288330148144097565898373242222302340828961012542398300330622370761419354596759943678870518032594444165736387099 : Int) * 372905412122811587493929364998271498017043136140464383397809153853005478768638390123432626078969493514030938173981746832301750244495409779434589581349125714083840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P02LogY) * q11EdgeS003G016082P02LogP6) / ((1 : Rat) - (q11EdgeS003G016082P02LogY ^ 2))))) + ((q11EdgeS003G016082P02LogUp - q11EdgeS003G016082P02LogDown) / q11EdgeS003G016082P02LogDown)) + ((q11EdgeS003G016082P02LogK : Rat) * L2.hi)) = N3.frac (45211351451230959740687262563860266411051706138722618217525726790288330148144097565898373242222302340828961012542398300330622370761419354596759943678870518032594444165736387099) (35563031399041327237503944873644971658424676527067602481633105645466373326171721470206511123558949805644124810598540003996062302064457872336825330862915584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11854343799680442412501314957881657219474892175689200827211035215155457775390573823402170374519649935214708270199513334665354100688152624112275110287638528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1397811285271 : Int) * 11854343799680442412501314957881657219474892175689200827211035215155457775390573823402170374519649935214708270199513334665354100688152624112275110287638528000000000000000000000 ≤ (15070450483731554382568300420222621379491050390866239329963047023868591361120862921309514428112323847800685452325054336312581525764299485493604824636909740518922117223504820727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9658998091975615282622751792288273871116499852567878691694761097103000374790457231707623673932088783588455259412084784573644730442122255508371641211318949384071045326833713152 rfl
  have hInt115 : (15070450483731554382568300420222621379491050390866239329963047023868591361120862921309514428112323847800685452325054336312581525764299485493604824636909740518922117223504820727 : Int) * 1099511627776 < ((1397811285271 : Int)+1) * 11854343799680442412501314957881657219474892175689200827211035215155457775390573823402170374519649935214708270199513334665354100688152624112275110287638528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2195345707704827129878563165593383348358392323121322135516274118052457400600116591694546700587561151626253010787428550091709370246030368603903469076319578615928954673166286847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082P02LogY) * q11EdgeS003G016082P02LogP6) / ((1 : Rat) - (q11EdgeS003G016082P02LogY ^ 2))))) + ((q11EdgeS003G016082P02LogK : Rat) * L2.lo))) = N3.frac (1397811285271) 1099511627776 := root129_rdn_cert (1397811285271 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (35563031399041327237503944873644971658424676527067602481633105645466373326171721470206511123558949805644124810598540003996062302064457872336825330862915584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1397811285273 : Int)-1) * 35563031399041327237503944873644971658424676527067602481633105645466373326171721470206511123558949805644124810598540003996062302064457872336825330862915584000000000000000000000 < (45211351451230959740687262563860266411051706138722618217525726790288330148144097565898373242222302340828961012542398300330622370761419354596759943678870518032594444165736387099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33322488909644533539595198541868469587702899617155338513063210650140276437319022461345951729317366765004736819014459379341425591798563940210323786875799481122761304934736461823 rfl
  have hInt119 : (45211351451230959740687262563860266411051706138722618217525726790288330148144097565898373242222302340828961012542398300330622370761419354596759943678870518032594444165736387099 : Int) * 1099511627776 ≤ (1397811285273 : Int) * 35563031399041327237503944873644971658424676527067602481633105645466373326171721470206511123558949805644124810598540003996062302064457872336825330862915584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2240542489396793697908746331776502070721776909912263968569894995326096888852699008860559394241583040639387991584080624654636710265893932126501543987116102877238695065263538176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P02LogY) * q11EdgeS003G016082P02LogP6) / ((1 : Rat) - (q11EdgeS003G016082P02LogY ^ 2))))) + ((q11EdgeS003G016082P02LogUp - q11EdgeS003G016082P02LogDown) / q11EdgeS003G016082P02LogDown)) + ((q11EdgeS003G016082P02LogK : Rat) * L2.hi))) = N3.frac (1397811285273) 1099511627776 := root129_rup_cert (1397811285273 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G016082P02LogPositive.lo = N3.frac (1397811285271) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G016082P02LogPositive.hi = N3.frac (1397811285273) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1397811285271 : Int) * 1099511627776 = (1397811285271 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082P02LogY) * q11EdgeS003G016082P02LogP6) / ((1 : Rat) - (q11EdgeS003G016082P02LogY ^ 2))))) + ((q11EdgeS003G016082P02LogK : Rat) * L2.lo))) = q11EdgeS003G016082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1397811285273 : Int) * 1099511627776 = (1397811285273 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G016082P02LogY * q11EdgeS003G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P02LogY) * q11EdgeS003G016082P02LogP6) / ((1 : Rat) - (q11EdgeS003G016082P02LogY ^ 2))))) + ((q11EdgeS003G016082P02LogUp - q11EdgeS003G016082P02LogDown) / q11EdgeS003G016082P02LogDown)) + ((q11EdgeS003G016082P02LogK : Rat) * L2.hi))) = q11EdgeS003G016082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G016082P02LogValue : QI := ⟨((1397811285271 : Rat) / 1099511627776), ((1397811285273 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G016082P02LogValue_exact : logI q11EdgeS003G016082P02LogArgument = q11EdgeS003G016082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G016082P02LogArgument q11EdgeS003G016082P02LogK q11EdgeS003G016082P02LogPositive q11EdgeS003G016082P02LogValue q11EdgeS003G016082P02LogK_exact q11EdgeS003G016082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P02LogArgument = N3.frac (22446260139803058177512575365855927947321) (6295417929987668396101649332458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6295417929987668396101649332458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6295417929987668396101649332458024999999 rfl
  have hInt7 : (0 : Int) * 6295417929987668396101649332458025000000 < (22446260139803058177512575365855927947321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22446260139803058177512575365855927947320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G016082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082P02LogPositive.lo = N3.frac (1397811285271) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G016082P02LogPositive.hi = N3.frac (1397811285273) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G016082P02LogValue.lo = N3.frac (1397811285271) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G016082P02LogValue.hi = N3.frac (1397811285273) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1397811285271 : Int) * 1099511627776 = (1397811285271 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G016082P02LogPositive.lo = q11EdgeS003G016082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1397811285273 : Int) * 1099511627776 = (1397811285273 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G016082P02LogPositive.hi = q11EdgeS003G016082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G016082P02AtanMagnitude : Rat := ((148145120926130082389 : Rat) / 22344647806250000000)
def q11EdgeS003G016082P02AtanReduced : Rat := ((22344647806250000000 : Rat) / 148145120926130082389)
def q11EdgeS003G016082P02AtanRatio : Rat := ((-58766529701130082389 : Rat) / 614925131510770329556)
def q11EdgeS003G016082P02AtanDown : Rat := ((-820913995 : Rat) / 8589934592)
def q11EdgeS003G016082P02AtanUp : Rat := ((-105076991359 : Rat) / 1099511627776)
def q11EdgeS003G016082P02AtanIndex : Nat := 1
theorem q11EdgeS003G016082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G016082P02AtanArgument = q11EdgeS003G016082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G016082P02AtanArgument = N3.frac (148145120926130082389) (22344647806250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt5 : (0 : Int) * 22344647806250000000 ≤ (148145120926130082389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148145120926130082389 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G016082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G016082P02AtanMagnitude = N3.frac (148145120926130082389) (22344647806250000000) := rfl
  have hInt8 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148145120926130082389 : Int) * 22344647806250000000 = (148145120926130082389 : Int) * 22344647806250000000 := rfl
  have hBridge11 : q11EdgeS003G016082P02AtanArgument = q11EdgeS003G016082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G016082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G016082P02AtanMagnitude = q11EdgeS003G016082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G016082P02AtanMagnitude = N3.frac (148145120926130082389) (22344647806250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt5 : (1 : Int) * 22344647806250000000 < (148145120926130082389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125800473119880082388 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G016082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (148145120926130082389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148145120926130082389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 22344647806250000000 * (148145120926130082389 : Int) = (22344647806250000000 : Int) * 1 * (148145120926130082389 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G016082P02AtanMagnitude) = N3.frac (22344647806250000000) (148145120926130082389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G016082P02AtanReduced = N3.frac (22344647806250000000) (148145120926130082389) := rfl
  have hInt14 : (148145120926130082389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (148145120926130082389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (22344647806250000000 : Int) * 148145120926130082389 = (22344647806250000000 : Int) * 148145120926130082389 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G016082P02AtanMagnitude) = q11EdgeS003G016082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G016082P02AtanIndex_exact : atIdx q11EdgeS003G016082P02AtanReduced = q11EdgeS003G016082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G016082P02AtanReduced = N3.frac (22344647806250000000) (148145120926130082389) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (148145120926130082389 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148145120926130082388 rfl
  have hInt12 : (1 : Int) * 148145120926130082389 ≤ (22344647806250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30612061523869917611 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G016082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (148145120926130082389 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148145120926130082388 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (22344647806250000000 : Int) * 8 < (3 : Int) * 148145120926130082389 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265678180328390247166 rfl
  have hBridge25 : q11EdgeS003G016082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G016082P02AtanIndex]
theorem q11EdgeS003G016082P02AtanRatio_exact : (q11EdgeS003G016082P02AtanReduced - (q11EdgeS003G016082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G016082P02AtanReduced * ((q11EdgeS003G016082P02AtanIndex : Rat) / 4)) = q11EdgeS003G016082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G016082P02AtanReduced = N3.frac (22344647806250000000) (148145120926130082389) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G016082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G016082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G016082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G016082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (148145120926130082389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (592580483704520329556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((22344647806250000000 : Int) * 4 - (1 : Int) * 148145120926130082389) * (592580483704520329556 : Int) = (-58766529701130082389 : Int) * 148145120926130082389 * 4 := rfl
  have hBridge16 : (q11EdgeS003G016082P02AtanReduced - ((q11EdgeS003G016082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-58766529701130082389) (592580483704520329556) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (148145120926130082389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (148145120926130082389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22344647806250000000 : Int) * (1 : Int) * (148145120926130082389 : Int) = (5586161951562500000 : Int) * 148145120926130082389 * 4 := rfl
  have hBridge22 : (q11EdgeS003G016082P02AtanReduced * ((q11EdgeS003G016082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (5586161951562500000) (148145120926130082389) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (148145120926130082389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148145120926130082389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 148145120926130082389 + (5586161951562500000 : Int) * 1) * (148145120926130082389 : Int) = (153731282877692582389 : Int) * 1 * 148145120926130082389 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G016082P02AtanReduced * ((q11EdgeS003G016082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (153731282877692582389) (148145120926130082389) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (592580483704520329556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (148145120926130082389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (614925131510770329556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153731282877692582389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-58766529701130082389 : Int) * 148145120926130082389 * (614925131510770329556 : Int) = (-58766529701130082389 : Int) * 592580483704520329556 * (153731282877692582389 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082P02AtanReduced - ((q11EdgeS003G016082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082P02AtanReduced * ((q11EdgeS003G016082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-58766529701130082389) (614925131510770329556) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G016082P02AtanRatio = N3.frac (-58766529701130082389) (614925131510770329556) := rfl
  have hInt35 : (614925131510770329556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (614925131510770329556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-58766529701130082389 : Int) * 614925131510770329556 = (-58766529701130082389 : Int) * 614925131510770329556 := rfl
  have hBridge38 : ((q11EdgeS003G016082P02AtanReduced - ((q11EdgeS003G016082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082P02AtanReduced * ((q11EdgeS003G016082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G016082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G016082P02AtanDown_exact : rdn q11EdgeS003G016082P02AtanRatio = q11EdgeS003G016082P02AtanDown := by
  have hBridge1 : q11EdgeS003G016082P02AtanRatio = N3.frac (-58766529701130082389) (614925131510770329556) := rfl
  have hInt2 : 0 < (614925131510770329556 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-105076991360 : Int) * 614925131510770329556 ≤ (-58766529701130082389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 367889991449783799296 rfl
  have hInt4 : (-58766529701130082389 : Int) * 1099511627776 < ((-105076991360 : Int)+1) * 614925131510770329556 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247035140060986530259 rfl
  have hBridge5 : (rdn q11EdgeS003G016082P02AtanRatio) = N3.frac (-105076991360) 1099511627776 := root129_rdn_cert (-105076991360 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082P02AtanDown = N3.frac (-820913995) (8589934592) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-105076991360 : Int) * 8589934592 = (-820913995 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G016082P02AtanRatio) = q11EdgeS003G016082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G016082P02AtanUp_exact : rup q11EdgeS003G016082P02AtanRatio = q11EdgeS003G016082P02AtanUp := by
  have hBridge1 : q11EdgeS003G016082P02AtanRatio = N3.frac (-58766529701130082389) (614925131510770329556) := rfl
  have hInt2 : 0 < (614925131510770329556 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-105076991359 : Int)-1) * 614925131510770329556 < (-58766529701130082389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367889991449783799295 rfl
  have hInt4 : (-58766529701130082389 : Int) * 1099511627776 ≤ (-105076991359 : Int) * 614925131510770329556 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247035140060986530260 rfl
  have hBridge5 : (rup q11EdgeS003G016082P02AtanRatio) = N3.frac (-105076991359) 1099511627776 := root129_rup_cert (-105076991359 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082P02AtanUp = N3.frac (-105076991359) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-105076991359 : Int) * 1099511627776 = (-105076991359 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G016082P02AtanRatio) = q11EdgeS003G016082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G016082P02AtanH0 : Rat := ((137379578113210298526308690234752333726193820095617771287677413113139922064260877126065288371136113387 : Rat) / (63 * 2 ^ 330))
def q11EdgeS003G016082P02AtanH1 : Rat := ((619109185152132940715253384628887745475375066134113476732613944381649916350696701 : Rat) / (63 * 2 ^ 264))
def q11EdgeS003G016082P02AtanH2 : Rat := ((25145330597494271511381423506992019776331730242326276616223047 : Rat) / (315 * 2 ^ 198))
def q11EdgeS003G016082P02AtanH3 : Rat := ((48655186632182978105654917476418659496589 : Rat) / (63 * 2 ^ 132))
def q11EdgeS003G016082P02AtanH4 : Rat := ((73235603741685320989 : Rat) / (9 * 2 ^ 66))
def q11EdgeS003G016082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082P02AtanP1 : Rat := ((673899787186860025 : Rat) / (1 * 2 ^ 66))
def q11EdgeS003G016082P02AtanP2 : Rat := ((454140923170495231127546018943000625 : Rat) / (1 * 2 ^ 132))
def q11EdgeS003G016082P02AtanP3 : Rat := ((306045471477440885198530850149260113616706445362515625 : Rat) / (1 * 2 ^ 198))
def q11EdgeS003G016082P02AtanP4 : Rat := ((206243978098149652291792783372734913396056271733247024269772678750390625 : Rat) / (1 * 2 ^ 264))
def q11EdgeS003G016082P02AtanP5 : Rat := ((138987772948914470677082915044008906540914598396609200311264971034532997849911835947265625 : Rat) / (1 * 2 ^ 330))
def q11EdgeS003G016082P02AtanP6 : Rat := ((93663830611849082398432403943078178176221635021123446991257152766125937164664156055200719832823828369140625 : Rat) / (1 * 2 ^ 396))
theorem q11EdgeS003G016082P02AtanH6_exact : hsum (-q11EdgeS003G016082P02AtanDown ^ 2) 6 0 = q11EdgeS003G016082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G016082P02AtanDown = N3.frac (-820913995) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-820913995 : Int) * (-820913995 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (673899787186860025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P02AtanDown ^ 2) = (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) := pow_two q11EdgeS003G016082P02AtanDown
  have hBridge8 : (q11EdgeS003G016082P02AtanDown ^ 2) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P02AtanDown ^ 2)) = N3.frac (-673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G016082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G016082P02AtanH5_exact : hsum (-q11EdgeS003G016082P02AtanDown ^ 2) 5 1 = q11EdgeS003G016082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G016082P02AtanDown = N3.frac (-820913995) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-820913995 : Int) * (-820913995 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (673899787186860025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P02AtanDown ^ 2) = (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) := pow_two q11EdgeS003G016082P02AtanDown
  have hBridge8 : (q11EdgeS003G016082P02AtanDown ^ 2) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P02AtanDown ^ 2)) = N3.frac (-673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-673899787186860025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P02AtanDown ^ 2)) * q11EdgeS003G016082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082P02AtanDown ^ 2)) * q11EdgeS003G016082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082P02AtanDown ^ 2)) * q11EdgeS003G016082P02AtanH6)) = q11EdgeS003G016082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P02AtanDown ^ 2) 5 0 q11EdgeS003G016082P02AtanH6 q11EdgeS003G016082P02AtanH5 q11EdgeS003G016082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_379b8f87c38f7743 : q11EdgeS003G016082P02AtanH4 = N3.frac (73235603741685320989) (((9 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS003G016082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P02AtanH4_exact : hsum (-q11EdgeS003G016082P02AtanDown ^ 2) 4 2 = q11EdgeS003G016082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G016082P02AtanDown = N3.frac (-820913995) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-820913995 : Int) * (-820913995 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (673899787186860025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P02AtanDown ^ 2) = (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) := pow_two q11EdgeS003G016082P02AtanDown
  have hBridge8 : (q11EdgeS003G016082P02AtanDown ^ 2) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P02AtanDown ^ 2)) = N3.frac (-673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P02AtanH4 = N3.frac (73235603741685320989) (((9 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_379b8f87c38f7743
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-673899787186860025 : Int) * (1 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (-61263617016987275 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P02AtanDown ^ 2)) * q11EdgeS003G016082P02AtanH5) = N3.frac (-61263617016987275) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 66 : Nat) : Int) + (-61263617016987275 : Int) * 9) * (((9 * 2 ^ 66 : Nat) : Int) : Int) = (73235603741685320989 : Int) * 9 * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082P02AtanDown ^ 2)) * q11EdgeS003G016082P02AtanH5)) = N3.frac (73235603741685320989) (((9 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (73235603741685320989 : Int) * ((9 * 2 ^ 66 : Nat) : Int) = (73235603741685320989 : Int) * ((9 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082P02AtanDown ^ 2)) * q11EdgeS003G016082P02AtanH5)) = q11EdgeS003G016082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P02AtanDown ^ 2) 4 1 q11EdgeS003G016082P02AtanH5 q11EdgeS003G016082P02AtanH4 q11EdgeS003G016082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_150a7827ffd0ffae : q11EdgeS003G016082P02AtanH3 = N3.frac (48655186632182978105654917476418659496589) (((63 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS003G016082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P02AtanH3_exact : hsum (-q11EdgeS003G016082P02AtanDown ^ 2) 3 3 = q11EdgeS003G016082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G016082P02AtanDown = N3.frac (-820913995) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-820913995 : Int) * (-820913995 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (673899787186860025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P02AtanDown ^ 2) = (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) := pow_two q11EdgeS003G016082P02AtanDown
  have hBridge8 : (q11EdgeS003G016082P02AtanDown ^ 2) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P02AtanDown ^ 2)) = N3.frac (-673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P02AtanH3 = N3.frac (48655186632182978105654917476418659496589) (((63 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_150a7827ffd0ffae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P02AtanH4 = N3.frac (73235603741685320989) (((9 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_379b8f87c38f7743
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-673899787186860025 : Int) * (73235603741685320989 : Int) * (((9 * 2 ^ 132 : Nat) : Int) : Int) = (-49353457776022947581575141965137564725 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((9 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P02AtanDown ^ 2)) * q11EdgeS003G016082P02AtanH4) = N3.frac (-49353457776022947581575141965137564725) (((9 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 132 : Nat) : Int) + (-49353457776022947581575141965137564725 : Int) * 7) * (((63 * 2 ^ 132 : Nat) : Int) : Int) = (48655186632182978105654917476418659496589 : Int) * 7 * ((9 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082P02AtanDown ^ 2)) * q11EdgeS003G016082P02AtanH4)) = N3.frac (48655186632182978105654917476418659496589) (((63 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (48655186632182978105654917476418659496589 : Int) * ((63 * 2 ^ 132 : Nat) : Int) = (48655186632182978105654917476418659496589 : Int) * ((63 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082P02AtanDown ^ 2)) * q11EdgeS003G016082P02AtanH4)) = q11EdgeS003G016082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P02AtanDown ^ 2) 3 2 q11EdgeS003G016082P02AtanH4 q11EdgeS003G016082P02AtanH3 q11EdgeS003G016082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fa94f4dd96b3515e : q11EdgeS003G016082P02AtanH2 = N3.frac (25145330597494271511381423506992019776331730242326276616223047) (((315 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS003G016082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P02AtanH2_exact : hsum (-q11EdgeS003G016082P02AtanDown ^ 2) 2 4 = q11EdgeS003G016082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G016082P02AtanDown = N3.frac (-820913995) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-820913995 : Int) * (-820913995 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (673899787186860025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P02AtanDown ^ 2) = (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) := pow_two q11EdgeS003G016082P02AtanDown
  have hBridge8 : (q11EdgeS003G016082P02AtanDown ^ 2) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P02AtanDown ^ 2)) = N3.frac (-673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P02AtanH2 = N3.frac (25145330597494271511381423506992019776331730242326276616223047) (((315 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_fa94f4dd96b3515e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P02AtanH3 = N3.frac (48655186632182978105654917476418659496589) (((63 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_150a7827ffd0ffae
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-673899787186860025 : Int) * (48655186632182978105654917476418659496589 : Int) * (((63 * 2 ^ 198 : Nat) : Int) : Int) = (-32788719916965065680895889476258242678593381950542107954725 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((63 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P02AtanDown ^ 2)) * q11EdgeS003G016082P02AtanH3) = N3.frac (-32788719916965065680895889476258242678593381950542107954725) (((63 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 198 : Nat) : Int) + (-32788719916965065680895889476258242678593381950542107954725 : Int) * 5) * (((315 * 2 ^ 198 : Nat) : Int) : Int) = (25145330597494271511381423506992019776331730242326276616223047 : Int) * 5 * ((63 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082P02AtanDown ^ 2)) * q11EdgeS003G016082P02AtanH3)) = N3.frac (25145330597494271511381423506992019776331730242326276616223047) (((315 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (25145330597494271511381423506992019776331730242326276616223047 : Int) * ((315 * 2 ^ 198 : Nat) : Int) = (25145330597494271511381423506992019776331730242326276616223047 : Int) * ((315 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082P02AtanDown ^ 2)) * q11EdgeS003G016082P02AtanH3)) = q11EdgeS003G016082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P02AtanDown ^ 2) 2 3 q11EdgeS003G016082P02AtanH3 q11EdgeS003G016082P02AtanH2 q11EdgeS003G016082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_48bca11b85138e25 : q11EdgeS003G016082P02AtanH1 = N3.frac (619109185152132940715253384628887745475375066134113476732613944381649916350696701) (((63 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS003G016082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P02AtanH1_exact : hsum (-q11EdgeS003G016082P02AtanDown ^ 2) 1 5 = q11EdgeS003G016082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G016082P02AtanDown = N3.frac (-820913995) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-820913995 : Int) * (-820913995 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (673899787186860025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P02AtanDown ^ 2) = (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) := pow_two q11EdgeS003G016082P02AtanDown
  have hBridge8 : (q11EdgeS003G016082P02AtanDown ^ 2) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P02AtanDown ^ 2)) = N3.frac (-673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P02AtanH1 = N3.frac (619109185152132940715253384628887745475375066134113476732613944381649916350696701) (((63 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_48bca11b85138e25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P02AtanH2 = N3.frac (25145330597494271511381423506992019776331730242326276616223047) (((315 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_fa94f4dd96b3515e
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-673899787186860025 : Int) * (25145330597494271511381423506992019776331730242326276616223047 : Int) * (((63 * 2 ^ 264 : Nat) : Int) : Int) = (-3389086587678925881864230777818447143804371428370195543510027244891068593599235 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((315 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P02AtanDown ^ 2)) * q11EdgeS003G016082P02AtanH2) = N3.frac (-3389086587678925881864230777818447143804371428370195543510027244891068593599235) (((63 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 264 : Nat) : Int) + (-3389086587678925881864230777818447143804371428370195543510027244891068593599235 : Int) * 3) * (((63 * 2 ^ 264 : Nat) : Int) : Int) = (619109185152132940715253384628887745475375066134113476732613944381649916350696701 : Int) * 3 * ((63 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082P02AtanDown ^ 2)) * q11EdgeS003G016082P02AtanH2)) = N3.frac (619109185152132940715253384628887745475375066134113476732613944381649916350696701) (((63 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (619109185152132940715253384628887745475375066134113476732613944381649916350696701 : Int) * ((63 * 2 ^ 264 : Nat) : Int) = (619109185152132940715253384628887745475375066134113476732613944381649916350696701 : Int) * ((63 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082P02AtanDown ^ 2)) * q11EdgeS003G016082P02AtanH2)) = q11EdgeS003G016082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P02AtanDown ^ 2) 1 4 q11EdgeS003G016082P02AtanH2 q11EdgeS003G016082P02AtanH1 q11EdgeS003G016082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a6116ac5261d168b : q11EdgeS003G016082P02AtanH0 = N3.frac (137379578113210298526308690234752333726193820095617771287677413113139922064260877126065288371136113387) (((63 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS003G016082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P02AtanH0_exact : hsum (-q11EdgeS003G016082P02AtanDown ^ 2) 0 6 = q11EdgeS003G016082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G016082P02AtanDown = N3.frac (-820913995) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-820913995 : Int) * (-820913995 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (673899787186860025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P02AtanDown ^ 2) = (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) := pow_two q11EdgeS003G016082P02AtanDown
  have hBridge8 : (q11EdgeS003G016082P02AtanDown ^ 2) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P02AtanDown ^ 2)) = N3.frac (-673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P02AtanH0 = N3.frac (137379578113210298526308690234752333726193820095617771287677413113139922064260877126065288371136113387) (((63 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_a6116ac5261d168b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P02AtanH1 = N3.frac (619109185152132940715253384628887745475375066134113476732613944381649916350696701) (((63 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_48bca11b85138e25
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-673899787186860025 : Int) * (619109185152132940715253384628887745475375066134113476732613944381649916350696701 : Int) * (((63 * 2 ^ 330 : Nat) : Int) : Int) = (-417217548119452709158950073657812291055854050654612207146135090687116885299806037016041781316277525 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((63 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P02AtanDown ^ 2)) * q11EdgeS003G016082P02AtanH1) = N3.frac (-417217548119452709158950073657812291055854050654612207146135090687116885299806037016041781316277525) (((63 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 330 : Nat) : Int) + (-417217548119452709158950073657812291055854050654612207146135090687116885299806037016041781316277525 : Int) * 1) * (((63 * 2 ^ 330 : Nat) : Int) : Int) = (137379578113210298526308690234752333726193820095617771287677413113139922064260877126065288371136113387 : Int) * 1 * ((63 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082P02AtanDown ^ 2)) * q11EdgeS003G016082P02AtanH1)) = N3.frac (137379578113210298526308690234752333726193820095617771287677413113139922064260877126065288371136113387) (((63 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (137379578113210298526308690234752333726193820095617771287677413113139922064260877126065288371136113387 : Int) * ((63 * 2 ^ 330 : Nat) : Int) = (137379578113210298526308690234752333726193820095617771287677413113139922064260877126065288371136113387 : Int) * ((63 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082P02AtanDown ^ 2)) * q11EdgeS003G016082P02AtanH1)) = q11EdgeS003G016082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P02AtanDown ^ 2) 0 5 q11EdgeS003G016082P02AtanH1 q11EdgeS003G016082P02AtanH0 q11EdgeS003G016082P02AtanH1_exact hBridge33
theorem q11EdgeS003G016082P02AtanP0_exact : (q11EdgeS003G016082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G016082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G016082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_743b77640b3ee97c : q11EdgeS003G016082P02AtanP1 = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS003G016082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P02AtanP1_exact : (q11EdgeS003G016082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G016082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G016082P02AtanP1 = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_743b77640b3ee97c
  have hBridge2 : q11EdgeS003G016082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082P02AtanDown = N3.frac (-820913995) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-820913995 : Int) * (-820913995 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (673899787186860025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P02AtanDown ^ 2) = (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) := pow_two q11EdgeS003G016082P02AtanDown
  have hBridge10 : (q11EdgeS003G016082P02AtanDown ^ 2) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (673899787186860025 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (673899787186860025 : Int) * 1 * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P02AtanP0 * (q11EdgeS003G016082P02AtanDown ^ 2)) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (673899787186860025 : Int) * ((1 * 2 ^ 66 : Nat) : Int) = (673899787186860025 : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P02AtanP0 * (q11EdgeS003G016082P02AtanDown ^ 2)) = q11EdgeS003G016082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P02AtanDown ^ 2) 0 q11EdgeS003G016082P02AtanP0 q11EdgeS003G016082P02AtanP1 q11EdgeS003G016082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0a9bc66bc2526a22 : q11EdgeS003G016082P02AtanP2 = N3.frac (454140923170495231127546018943000625) (((1 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS003G016082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P02AtanP2_exact : (q11EdgeS003G016082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G016082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G016082P02AtanP2 = N3.frac (454140923170495231127546018943000625) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_0a9bc66bc2526a22
  have hBridge2 : q11EdgeS003G016082P02AtanP1 = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_743b77640b3ee97c
  have hBridge3 : q11EdgeS003G016082P02AtanDown = N3.frac (-820913995) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-820913995 : Int) * (-820913995 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (673899787186860025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P02AtanDown ^ 2) = (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) := pow_two q11EdgeS003G016082P02AtanDown
  have hBridge10 : (q11EdgeS003G016082P02AtanDown ^ 2) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (673899787186860025 : Int) * (673899787186860025 : Int) * (((1 * 2 ^ 132 : Nat) : Int) : Int) = (454140923170495231127546018943000625 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P02AtanP1 * (q11EdgeS003G016082P02AtanDown ^ 2)) = N3.frac (454140923170495231127546018943000625) (((1 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (454140923170495231127546018943000625 : Int) * ((1 * 2 ^ 132 : Nat) : Int) = (454140923170495231127546018943000625 : Int) * ((1 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P02AtanP1 * (q11EdgeS003G016082P02AtanDown ^ 2)) = q11EdgeS003G016082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P02AtanDown ^ 2) 1 q11EdgeS003G016082P02AtanP1 q11EdgeS003G016082P02AtanP2 q11EdgeS003G016082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b3a1a2e6561991cd : q11EdgeS003G016082P02AtanP3 = N3.frac (306045471477440885198530850149260113616706445362515625) (((1 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS003G016082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P02AtanP3_exact : (q11EdgeS003G016082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G016082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G016082P02AtanP3 = N3.frac (306045471477440885198530850149260113616706445362515625) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_b3a1a2e6561991cd
  have hBridge2 : q11EdgeS003G016082P02AtanP2 = N3.frac (454140923170495231127546018943000625) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_0a9bc66bc2526a22
  have hBridge3 : q11EdgeS003G016082P02AtanDown = N3.frac (-820913995) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-820913995 : Int) * (-820913995 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (673899787186860025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P02AtanDown ^ 2) = (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) := pow_two q11EdgeS003G016082P02AtanDown
  have hBridge10 : (q11EdgeS003G016082P02AtanDown ^ 2) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (454140923170495231127546018943000625 : Int) * (673899787186860025 : Int) * (((1 * 2 ^ 198 : Nat) : Int) : Int) = (306045471477440885198530850149260113616706445362515625 : Int) * ((1 * 2 ^ 132 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P02AtanP2 * (q11EdgeS003G016082P02AtanDown ^ 2)) = N3.frac (306045471477440885198530850149260113616706445362515625) (((1 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (306045471477440885198530850149260113616706445362515625 : Int) * ((1 * 2 ^ 198 : Nat) : Int) = (306045471477440885198530850149260113616706445362515625 : Int) * ((1 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P02AtanP2 * (q11EdgeS003G016082P02AtanDown ^ 2)) = q11EdgeS003G016082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P02AtanDown ^ 2) 2 q11EdgeS003G016082P02AtanP2 q11EdgeS003G016082P02AtanP3 q11EdgeS003G016082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4a1770d0c5c2d0d4 : q11EdgeS003G016082P02AtanP4 = N3.frac (206243978098149652291792783372734913396056271733247024269772678750390625) (((1 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS003G016082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P02AtanP4_exact : (q11EdgeS003G016082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G016082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G016082P02AtanP4 = N3.frac (206243978098149652291792783372734913396056271733247024269772678750390625) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_4a1770d0c5c2d0d4
  have hBridge2 : q11EdgeS003G016082P02AtanP3 = N3.frac (306045471477440885198530850149260113616706445362515625) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_b3a1a2e6561991cd
  have hBridge3 : q11EdgeS003G016082P02AtanDown = N3.frac (-820913995) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-820913995 : Int) * (-820913995 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (673899787186860025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P02AtanDown ^ 2) = (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) := pow_two q11EdgeS003G016082P02AtanDown
  have hBridge10 : (q11EdgeS003G016082P02AtanDown ^ 2) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (306045471477440885198530850149260113616706445362515625 : Int) * (673899787186860025 : Int) * (((1 * 2 ^ 264 : Nat) : Int) : Int) = (206243978098149652291792783372734913396056271733247024269772678750390625 : Int) * ((1 * 2 ^ 198 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P02AtanP3 * (q11EdgeS003G016082P02AtanDown ^ 2)) = N3.frac (206243978098149652291792783372734913396056271733247024269772678750390625) (((1 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (206243978098149652291792783372734913396056271733247024269772678750390625 : Int) * ((1 * 2 ^ 264 : Nat) : Int) = (206243978098149652291792783372734913396056271733247024269772678750390625 : Int) * ((1 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P02AtanP3 * (q11EdgeS003G016082P02AtanDown ^ 2)) = q11EdgeS003G016082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P02AtanDown ^ 2) 3 q11EdgeS003G016082P02AtanP3 q11EdgeS003G016082P02AtanP4 q11EdgeS003G016082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_012ee51472d08dc9 : q11EdgeS003G016082P02AtanP5 = N3.frac (138987772948914470677082915044008906540914598396609200311264971034532997849911835947265625) (((1 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS003G016082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P02AtanP5_exact : (q11EdgeS003G016082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G016082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G016082P02AtanP5 = N3.frac (138987772948914470677082915044008906540914598396609200311264971034532997849911835947265625) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_012ee51472d08dc9
  have hBridge2 : q11EdgeS003G016082P02AtanP4 = N3.frac (206243978098149652291792783372734913396056271733247024269772678750390625) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_4a1770d0c5c2d0d4
  have hBridge3 : q11EdgeS003G016082P02AtanDown = N3.frac (-820913995) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-820913995 : Int) * (-820913995 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (673899787186860025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P02AtanDown ^ 2) = (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) := pow_two q11EdgeS003G016082P02AtanDown
  have hBridge10 : (q11EdgeS003G016082P02AtanDown ^ 2) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (206243978098149652291792783372734913396056271733247024269772678750390625 : Int) * (673899787186860025 : Int) * (((1 * 2 ^ 330 : Nat) : Int) : Int) = (138987772948914470677082915044008906540914598396609200311264971034532997849911835947265625 : Int) * ((1 * 2 ^ 264 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P02AtanP4 * (q11EdgeS003G016082P02AtanDown ^ 2)) = N3.frac (138987772948914470677082915044008906540914598396609200311264971034532997849911835947265625) (((1 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (138987772948914470677082915044008906540914598396609200311264971034532997849911835947265625 : Int) * ((1 * 2 ^ 330 : Nat) : Int) = (138987772948914470677082915044008906540914598396609200311264971034532997849911835947265625 : Int) * ((1 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P02AtanP4 * (q11EdgeS003G016082P02AtanDown ^ 2)) = q11EdgeS003G016082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P02AtanDown ^ 2) 4 q11EdgeS003G016082P02AtanP4 q11EdgeS003G016082P02AtanP5 q11EdgeS003G016082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_810b5bc2caf6294b : q11EdgeS003G016082P02AtanP6 = N3.frac (93663830611849082398432403943078178176221635021123446991257152766125937164664156055200719832823828369140625) (((1 * 2 ^ 396 : Nat) : Int)) := by simp only [q11EdgeS003G016082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P02AtanP6_exact : (q11EdgeS003G016082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G016082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G016082P02AtanP6 = N3.frac (93663830611849082398432403943078178176221635021123446991257152766125937164664156055200719832823828369140625) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_810b5bc2caf6294b
  have hBridge2 : q11EdgeS003G016082P02AtanP5 = N3.frac (138987772948914470677082915044008906540914598396609200311264971034532997849911835947265625) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_012ee51472d08dc9
  have hBridge3 : q11EdgeS003G016082P02AtanDown = N3.frac (-820913995) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-820913995 : Int) * (-820913995 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (673899787186860025 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P02AtanDown ^ 2) = (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanDown) := pow_two q11EdgeS003G016082P02AtanDown
  have hBridge10 : (q11EdgeS003G016082P02AtanDown ^ 2) = N3.frac (673899787186860025) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (138987772948914470677082915044008906540914598396609200311264971034532997849911835947265625 : Int) * (673899787186860025 : Int) * (((1 * 2 ^ 396 : Nat) : Int) : Int) = (93663830611849082398432403943078178176221635021123446991257152766125937164664156055200719832823828369140625 : Int) * ((1 * 2 ^ 330 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P02AtanP5 * (q11EdgeS003G016082P02AtanDown ^ 2)) = N3.frac (93663830611849082398432403943078178176221635021123446991257152766125937164664156055200719832823828369140625) (((1 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93663830611849082398432403943078178176221635021123446991257152766125937164664156055200719832823828369140625 : Int) * ((1 * 2 ^ 396 : Nat) : Int) = (93663830611849082398432403943078178176221635021123446991257152766125937164664156055200719832823828369140625 : Int) * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P02AtanP5 * (q11EdgeS003G016082P02AtanDown ^ 2)) = q11EdgeS003G016082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P02AtanDown ^ 2) 5 q11EdgeS003G016082P02AtanP5 q11EdgeS003G016082P02AtanP6 q11EdgeS003G016082P02AtanP5_exact hBridge19
def q11EdgeS003G016082P02AtanSeries : QI := ⟨((-108178985440943300771826648023366857677106973035739411459270086174836520750329865709150910481851902173034881064801928009861702747205 : Rat) / (819 * 2 ^ 429)), ((-108178985439900964859810344895275782147028655081595542199001989331422453658233348549250890194575204221832807463911877002278362807227 : Rat) / (819 * 2 ^ 429))⟩
def q11EdgeS003G016082P02AtanShifted : QI := ⟨((81048873536297785218409648658325634359031902068283035403519055916416957605305776599023390263656641206429010878519145709846354882662346983976174583 : Rat) / (390529632568359375 * 2 ^ 429)), ((81048873536794809713671374850597831557934527710562209642383257847486742183229141207989929235733775022419369536112558739538577164001701272710577161 : Rat) / (390529632568359375 * 2 ^ 429))⟩
def q11EdgeS003G016082P02AtanPositive : QI := ⟨((769387857992506367198022685200291453858572317382173450109822717697083701220745727569058625740498056425861194923717878308655172537214841585932141559 : Rat) / (390529632568359375 * 2 ^ 429)), ((769387857993003391695991435584759719070183036210846821756784236804892217391639728994673856427687885203005703398061925429798280831796666526922472457 : Rat) / (390529632568359375 * 2 ^ 429))⟩
def q11EdgeS003G016082P02AtanValue : QI := ⟨((1562510779495 : Rat) / 1099511627776), ((1562510779497 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f1cc0e3c225ef3e5 : q11EdgeS003G016082P02AtanSeries.lo = N3.frac (-108178985440943300771826648023366857677106973035739411459270086174836520750329865709150910481851902173034881064801928009861702747205) (((819 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G016082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6f110a82d2ffd22 : q11EdgeS003G016082P02AtanSeries.hi = N3.frac (-108178985439900964859810344895275782147028655081595542199001989331422453658233348549250890194575204221832807463911877002278362807227) (((819 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G016082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P02AtanSeries_exact : atser q11EdgeS003G016082P02AtanRatio = q11EdgeS003G016082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G016082P02AtanRatio q11EdgeS003G016082P02AtanDown q11EdgeS003G016082P02AtanUp q11EdgeS003G016082P02AtanH0 q11EdgeS003G016082P02AtanP6 q11EdgeS003G016082P02AtanSeries
    q11EdgeS003G016082P02AtanDown_exact q11EdgeS003G016082P02AtanUp_exact q11EdgeS003G016082P02AtanH0_exact q11EdgeS003G016082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P02AtanDown = N3.frac (-820913995) (8589934592) := rfl
  have hBridge5 : q11EdgeS003G016082P02AtanUp = N3.frac (-105076991359) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G016082P02AtanH0 = N3.frac (137379578113210298526308690234752333726193820095617771287677413113139922064260877126065288371136113387) (((63 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_a6116ac5261d168b
  have hBridge7 : q11EdgeS003G016082P02AtanP6 = N3.frac (93663830611849082398432403943078178176221635021123446991257152766125937164664156055200719832823828369140625) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_810b5bc2caf6294b
  have hInt8 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-820913995 : Int) * 1 < (0 : Int) * 8589934592 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 820913994 rfl
  have hBridge11 : q11EdgeS003G016082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (-820913995 : Int) * (137379578113210298526308690234752333726193820095617771287677413113139922064260877126065288371136113387 : Int) * (((63 * 2 ^ 363 : Nat) : Int) : Int) = (-112776818300330028438374679503828026114743004999004866620763559469973080415761043363762374507576389529295151065 : Int) * 8589934592 * ((63 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanH0) = N3.frac (-112776818300330028438374679503828026114743004999004866620763559469973080415761043363762374507576389529295151065) (((63 * 2 ^ 363 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G016082P02AtanDown) = N3.frac (820913995) (8589934592) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-820913995) (8589934592))
  have hInt18 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (820913995 : Int) * (93663830611849082398432403943078178176221635021123446991257152766125937164664156055200719832823828369140625 : Int) * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (76889949374576324568781326458366059843963916410622358257763639349565743750963425180578263444839141077705565185546875 : Int) * 8589934592 * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G016082P02AtanDown) * q11EdgeS003G016082P02AtanP6) = N3.frac (76889949374576324568781326458366059843963916410622358257763639349565743750963425180578263444839141077705565185546875) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (76889949374576324568781326458366059843963916410622358257763639349565743750963425180578263444839141077705565185546875 : Int) * 1 * (((13 * 2 ^ 429 : Nat) : Int) : Int) = (76889949374576324568781326458366059843963916410622358257763639349565743750963425180578263444839141077705565185546875 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G016082P02AtanDown) * q11EdgeS003G016082P02AtanP6) / (13 : Rat)) = N3.frac (76889949374576324568781326458366059843963916410622358257763639349565743750963425180578263444839141077705565185546875) (((13 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((63 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt33 : ((-112776818300330028438374679503828026114743004999004866620763559469973080415761043363762374507576389529295151065 : Int) * ((13 * 2 ^ 429 : Nat) : Int) - (76889949374576324568781326458366059843963916410622358257763639349565743750963425180578263444839141077705565185546875 : Int) * ((63 * 2 ^ 363 : Nat) : Int)) * (((819 * 2 ^ 429 : Nat) : Int) : Int) = (-108178985440943300771826648023366857677106973035739411459270086174836520750329865709150910481851902173034881064801928009861702747205 : Int) * ((63 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanH0) - (((-q11EdgeS003G016082P02AtanDown) * q11EdgeS003G016082P02AtanP6) / (13 : Rat))) = N3.frac (-108178985440943300771826648023366857677106973035739411459270086174836520750329865709150910481851902173034881064801928009861702747205) (((819 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((63 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt36 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt38 : ((-112776818300330028438374679503828026114743004999004866620763559469973080415761043363762374507576389529295151065 : Int) * ((13 * 2 ^ 429 : Nat) : Int) + (76889949374576324568781326458366059843963916410622358257763639349565743750963425180578263444839141077705565185546875 : Int) * ((63 * 2 ^ 363 : Nat) : Int)) * (((819 * 2 ^ 429 : Nat) : Int) : Int) = (-108178985440933612638205451406471191229973218912199072005802347757696042531771820425438289090279149311840831333026137108648323840955 : Int) * ((63 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanH0) + (((-q11EdgeS003G016082P02AtanDown) * q11EdgeS003G016082P02AtanP6) / (13 : Rat))) = N3.frac (-108178985440933612638205451406471191229973218912199072005802347757696042531771820425438289090279149311840831333026137108648323840955) (((819 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-105076991359 : Int) * 8589934592 - (-820913995 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge44 : (q11EdgeS003G016082P02AtanUp - q11EdgeS003G016082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt48 : ((-108178985440933612638205451406471191229973218912199072005802347757696042531771820425438289090279149311840831333026137108648323840955 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 429 : Nat) : Int) : Int) = (-108178985439900964859810344895275782147028655081595542199001989331422453658233348549250890194575204221832807463911877002278362807227 : Int) * ((819 * 2 ^ 429 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanH0) + (((-q11EdgeS003G016082P02AtanDown) * q11EdgeS003G016082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G016082P02AtanUp - q11EdgeS003G016082P02AtanDown)) = N3.frac (-108178985439900964859810344895275782147028655081595542199001989331422453658233348549250890194575204221832807463911877002278362807227) (((819 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G016082P02AtanSeries.lo = N3.frac (-108178985440943300771826648023366857677106973035739411459270086174836520750329865709150910481851902173034881064801928009861702747205) (((819 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_f1cc0e3c225ef3e5
  have hBridge53 : q11EdgeS003G016082P02AtanSeries.hi = N3.frac (-108178985439900964859810344895275782147028655081595542199001989331422453658233348549250890194575204221832807463911877002278362807227) (((819 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_b6f110a82d2ffd22
  have hInt54 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt56 : (-108178985440943300771826648023366857677106973035739411459270086174836520750329865709150910481851902173034881064801928009861702747205 : Int) * ((819 * 2 ^ 429 : Nat) : Int) = (-108178985440943300771826648023366857677106973035739411459270086174836520750329865709150910481851902173034881064801928009861702747205 : Int) * ((819 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanH0) - (((-q11EdgeS003G016082P02AtanDown) * q11EdgeS003G016082P02AtanP6) / (13 : Rat))) = q11EdgeS003G016082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt60 : (-108178985439900964859810344895275782147028655081595542199001989331422453658233348549250890194575204221832807463911877002278362807227 : Int) * ((819 * 2 ^ 429 : Nat) : Int) = (-108178985439900964859810344895275782147028655081595542199001989331422453658233348549250890194575204221832807463911877002278362807227 : Int) * ((819 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G016082P02AtanDown * q11EdgeS003G016082P02AtanH0) + (((-q11EdgeS003G016082P02AtanDown) * q11EdgeS003G016082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G016082P02AtanUp - q11EdgeS003G016082P02AtanDown)) = q11EdgeS003G016082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_14a3a4be1cef2b90 : q11EdgeS003G016082P02AtanShifted.lo = N3.frac (81048873536297785218409648658325634359031902068283035403519055916416957605305776599023390263656641206429010878519145709846354882662346983976174583) (((390529632568359375 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G016082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e673a082dab6d78 : q11EdgeS003G016082P02AtanShifted.hi = N3.frac (81048873536794809713671374850597831557934527710562209642383257847486742183229141207989929235733775022419369536112558739538577164001701272710577161) (((390529632568359375 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G016082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P02AtanShifted_exact : atanS q11EdgeS003G016082P02AtanReduced = q11EdgeS003G016082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G016082P02AtanReduced q11EdgeS003G016082P02AtanRatio q11EdgeS003G016082P02AtanIndex q11EdgeS003G016082P02AtanSeries q11EdgeS003G016082P02AtanShifted
    q11EdgeS003G016082P02AtanIndex_exact q11EdgeS003G016082P02AtanRatio_exact q11EdgeS003G016082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G016082P02AtanSeries.lo = N3.frac (-108178985440943300771826648023366857677106973035739411459270086174836520750329865709150910481851902173034881064801928009861702747205) (((819 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_f1cc0e3c225ef3e5
  have hBridge9 : q11EdgeS003G016082P02AtanSeries.hi = N3.frac (-108178985439900964859810344895275782147028655081595542199001989331422453658233348549250890194575204221832807463911877002278362807227) (((819 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_b6f110a82d2ffd22
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt12 : (((390529632568359375 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((819 * 2 ^ 429 : Nat) : Int) + (-108178985440943300771826648023366857677106973035739411459270086174836520750329865709150910481851902173034881064801928009861702747205 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 429 : Nat) : Int) : Int) = (81048873536297785218409648658325634359031902068283035403519055916416957605305776599023390263656641206429010878519145709846354882662346983976174583 : Int) * 1000000000000000000000 * ((819 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G016082P02AtanSeries.lo) = N3.frac (81048873536297785218409648658325634359031902068283035403519055916416957605305776599023390263656641206429010878519145709846354882662346983976174583) (((390529632568359375 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((819 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt17 : (((390529632568359375 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((819 * 2 ^ 429 : Nat) : Int) + (-108178985439900964859810344895275782147028655081595542199001989331422453658233348549250890194575204221832807463911877002278362807227 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 429 : Nat) : Int) : Int) = (81048873536794809713671374850597831557934527710562209642383257847486742183229141207989929235733775022419369536112558739538577164001701272710577161 : Int) * 1000000000000000000000 * ((819 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G016082P02AtanSeries.hi) = N3.frac (81048873536794809713671374850597831557934527710562209642383257847486742183229141207989929235733775022419369536112558739538577164001701272710577161) (((390529632568359375 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G016082P02AtanShifted.lo = N3.frac (81048873536297785218409648658325634359031902068283035403519055916416957605305776599023390263656641206429010878519145709846354882662346983976174583) (((390529632568359375 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_14a3a4be1cef2b90
  have hBridge21 : q11EdgeS003G016082P02AtanShifted.hi = N3.frac (81048873536794809713671374850597831557934527710562209642383257847486742183229141207989929235733775022419369536112558739538577164001701272710577161) (((390529632568359375 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_7e673a082dab6d78
  have hInt22 : (((390529632568359375 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (81048873536297785218409648658325634359031902068283035403519055916416957605305776599023390263656641206429010878519145709846354882662346983976174583 : Int) * ((390529632568359375 * 2 ^ 429 : Nat) : Int) = (81048873536297785218409648658325634359031902068283035403519055916416957605305776599023390263656641206429010878519145709846354882662346983976174583 : Int) * ((390529632568359375 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G016082P02AtanSeries.lo) = q11EdgeS003G016082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (81048873536794809713671374850597831557934527710562209642383257847486742183229141207989929235733775022419369536112558739538577164001701272710577161 : Int) * ((390529632568359375 * 2 ^ 429 : Nat) : Int) = (81048873536794809713671374850597831557934527710562209642383257847486742183229141207989929235733775022419369536112558739538577164001701272710577161 : Int) * ((390529632568359375 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G016082P02AtanSeries.hi) = q11EdgeS003G016082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G016082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9ab8cc83bfba6724 : q11EdgeS003G016082P02AtanPositive.lo = N3.frac (769387857992506367198022685200291453858572317382173450109822717697083701220745727569058625740498056425861194923717878308655172537214841585932141559) (((390529632568359375 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G016082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_013abc90fe6ee250 : q11EdgeS003G016082P02AtanPositive.hi = N3.frac (769387857993003391695991435584759719070183036210846821756784236804892217391639728994673856427687885203005703398061925429798280831796666526922472457) (((390529632568359375 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G016082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P02AtanPositive_exact : atanP q11EdgeS003G016082P02AtanMagnitude = q11EdgeS003G016082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G016082P02AtanMagnitude q11EdgeS003G016082P02AtanReduced q11EdgeS003G016082P02AtanShifted q11EdgeS003G016082P02AtanPositive
    q11EdgeS003G016082P02AtanReduced_exact q11EdgeS003G016082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P02AtanMagnitude = N3.frac (148145120926130082389) (22344647806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt7 : (1 : Int) * 22344647806250000000 < (148145120926130082389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125800473119880082388 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G016082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G016082P02AtanShifted.lo = N3.frac (81048873536297785218409648658325634359031902068283035403519055916416957605305776599023390263656641206429010878519145709846354882662346983976174583) (((390529632568359375 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_14a3a4be1cef2b90
  have hBridge24 : q11EdgeS003G016082P02AtanShifted.hi = N3.frac (81048873536794809713671374850597831557934527710562209642383257847486742183229141207989929235733775022419369536112558739538577164001701272710577161) (((390529632568359375 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_7e673a082dab6d78
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 429 : Nat) : Int) - (81048873536794809713671374850597831557934527710562209642383257847486742183229141207989929235733775022419369536112558739538577164001701272710577161 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 429 : Nat) : Int) : Int) = (769387857992506367198022685200291453858572317382173450109822717697083701220745727569058625740498056425861194923717878308655172537214841585932141559 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082P02AtanShifted.hi) = N3.frac (769387857992506367198022685200291453858572317382173450109822717697083701220745727569058625740498056425861194923717878308655172537214841585932141559) (((390529632568359375 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 429 : Nat) : Int) - (81048873536297785218409648658325634359031902068283035403519055916416957605305776599023390263656641206429010878519145709846354882662346983976174583 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 429 : Nat) : Int) : Int) = (769387857993003391695991435584759719070183036210846821756784236804892217391639728994673856427687885203005703398061925429798280831796666526922472457 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082P02AtanShifted.lo) = N3.frac (769387857993003391695991435584759719070183036210846821756784236804892217391639728994673856427687885203005703398061925429798280831796666526922472457) (((390529632568359375 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G016082P02AtanPositive.lo = N3.frac (769387857992506367198022685200291453858572317382173450109822717697083701220745727569058625740498056425861194923717878308655172537214841585932141559) (((390529632568359375 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_9ab8cc83bfba6724
  have hBridge46 : q11EdgeS003G016082P02AtanPositive.hi = N3.frac (769387857993003391695991435584759719070183036210846821756784236804892217391639728994673856427687885203005703398061925429798280831796666526922472457) (((390529632568359375 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_013abc90fe6ee250
  have hInt47 : (((390529632568359375 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (769387857992506367198022685200291453858572317382173450109822717697083701220745727569058625740498056425861194923717878308655172537214841585932141559 : Int) * ((390529632568359375 * 2 ^ 429 : Nat) : Int) = (769387857992506367198022685200291453858572317382173450109822717697083701220745727569058625740498056425861194923717878308655172537214841585932141559 : Int) * ((390529632568359375 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082P02AtanShifted.hi) = q11EdgeS003G016082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (769387857993003391695991435584759719070183036210846821756784236804892217391639728994673856427687885203005703398061925429798280831796666526922472457 : Int) * ((390529632568359375 * 2 ^ 429 : Nat) : Int) = (769387857993003391695991435584759719070183036210846821756784236804892217391639728994673856427687885203005703398061925429798280831796666526922472457 : Int) * ((390529632568359375 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082P02AtanShifted.lo) = q11EdgeS003G016082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G016082P02AtanValue_exact : atanI q11EdgeS003G016082P02AtanArgument = q11EdgeS003G016082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G016082P02AtanArgument q11EdgeS003G016082P02AtanMagnitude q11EdgeS003G016082P02AtanPositive q11EdgeS003G016082P02AtanValue
    q11EdgeS003G016082P02AtanMagnitude_exact q11EdgeS003G016082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P02AtanArgument = N3.frac (148145120926130082389) (22344647806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt7 : (0 : Int) * 22344647806250000000 ≤ (148145120926130082389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148145120926130082389 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G016082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082P02AtanPositive.lo = N3.frac (769387857992506367198022685200291453858572317382173450109822717697083701220745727569058625740498056425861194923717878308655172537214841585932141559) (((390529632568359375 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_9ab8cc83bfba6724
  have hBridge10 : q11EdgeS003G016082P02AtanPositive.hi = N3.frac (769387857993003391695991435584759719070183036210846821756784236804892217391639728994673856427687885203005703398061925429798280831796666526922472457) (((390529632568359375 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_013abc90fe6ee250
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1562510779495 : Int) * ((390529632568359375 * 2 ^ 429 : Nat) : Int) ≤ (769387857992506367198022685200291453858572317382173450109822717697083701220745727569058625740498056425861194923717878308655172537214841585932141559 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 410422125830644619567736927450907447428392556994543296246085346803878115427214034899654932073935081232330269728202602266062729574226347813748342784 rfl
  have hInt13 : (769387857992506367198022685200291453858572317382173450109822717697083701220745727569058625740498056425861194923717878308655172537214841585932141559 : Int) * 1099511627776 < ((1562510779495 : Int)+1) * ((390529632568359375 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 130982712608568982973881709827932034191070878353203022348042016525860227595324957331175031276191737057846932920291528185122934425773652186251657215 rfl
  have hBridge14 : (rdn q11EdgeS003G016082P02AtanPositive.lo) = N3.frac (1562510779495) 1099511627776 := root129_rdn_cert (1562510779495 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1562510779497 : Int)-1) * ((390529632568359375 * 2 ^ 429 : Nat) : Int) < (769387857993003391695991435584759719070183036210846821756784236804892217391639728994673856427687885203005703398061925429798280831796666526922472457 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 415501502197600957833446401205042519973040043823662856312226830649021873036941917798660678592694320747602651103414138634786727667180218950596165631 rfl
  have hInt17 : (769387857993003391695991435584759719070183036210846821756784236804892217391639728994673856427687885203005703398061925429798280831796666526922472457 : Int) * 1099511627776 ≤ (1562510779497 : Int) * ((390529632568359375 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 125903336241612644708172236073796961646423391524083462281900532680716469985597074432169284757432497542574551545079991816398936332819781049403834368 rfl
  have hBridge18 : (rup q11EdgeS003G016082P02AtanPositive.hi) = N3.frac (1562510779497) 1099511627776 := root129_rup_cert (1562510779497 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G016082P02AtanValue.lo = N3.frac (1562510779495) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G016082P02AtanValue.hi = N3.frac (1562510779497) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1562510779495 : Int) * 1099511627776 = (1562510779495 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G016082P02AtanPositive.lo) = q11EdgeS003G016082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1562510779497 : Int) * 1099511627776 = (1562510779497 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G016082P02AtanPositive.hi) = q11EdgeS003G016082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G016082P02 : EV := ⟨⟨((-38494042951 : Rat) / 137438953472), ((-307952343605 : Rat) / 1099511627776)⟩, ⟨((1397811285271 : Rat) / 2199023255552), ((1397811285273 : Rat) / 2199023255552)⟩, ⟨((1562510779495 : Rat) / 1099511627776), ((1562510779497 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G016082P02AtU_exact : edge q11EdgeS003G016082P02U q11EdgeS003G016082Y = q11EdgeS003G016082P02 := by
  refine q11Edge082_exact q11EdgeS003G016082P02U q11EdgeS003G016082Y q11EdgeS003G016082P02LogArgument q11EdgeS003G016082P02AtanArgument q11EdgeS003G016082P02LogValue q11EdgeS003G016082P02AtanValue q11EdgeS003G016082P02
    q11EdgeS003G016082P02LogArgument_exact q11EdgeS003G016082P02AtanArgument_exact q11EdgeS003G016082P02LogValue_exact q11EdgeS003G016082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P02U = N3.frac (148145120926130082389) (79343669753721805000) := rfl
  have hBridge5 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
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
  have hInt17 : 0 < (79343669753721805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79343669753721804999 rfl
  have hInt18 : (0 : Int) * 79343669753721805000 ≤ (148145120926130082389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148145120926130082389 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G016082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15868733950744361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15868733950744360 rfl
  have hInt22 : (0 : Int) * 15868733950744361 ≤ (4468929561250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4468929561250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G016082P02LogValue.lo = N3.frac (1397811285271) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G016082P02LogValue.hi = N3.frac (1397811285273) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1397811285271 : Int) * (2199023255552 : Int) = (1397811285271 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P02LogValue.lo) = N3.frac (1397811285271) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1397811285273 : Int) * (2199023255552 : Int) = (1397811285273 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P02LogValue.hi) = N3.frac (1397811285273) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G016082P02AtanValue.lo = N3.frac (1562510779495) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G016082P02AtanValue.hi = N3.frac (1562510779497) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1397811285271 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-801211970281 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P02LogValue.lo) - (1 : Rat)) = N3.frac (-801211970281) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (148145120926130082389 : Int) * (-801211970281 : Int) * (174478574969272077699629711360000 : Int) = (-118695644224741686767395549481309 : Int) * 79343669753721805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P02LogValue.lo) - (1 : Rat))) = N3.frac (-118695644224741686767395549481309) (174478574969272077699629711360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4468929561250000 : Int) * (1562510779495 : Int) * (1090491093557950485622685696 : Int) = (436421913266061615410546875 : Int) * 15868733950744361 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G016082Y * q11EdgeS003G016082P02AtanValue.lo) = N3.frac (436421913266061615410546875) (1090491093557950485622685696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-118695644224741686767395549481309 : Int) * 1090491093557950485622685696 + (436421913266061615410546875 : Int) * 174478574969272077699629711360000) * (174478574969272077699629711360000 : Int) = (-48868138102171828301708049481309 : Int) * 174478574969272077699629711360000 * 1090491093557950485622685696 := rfl
  have hBridge57 : ((q11EdgeS003G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P02AtanValue.lo)) = N3.frac (-48868138102171828301708049481309) (174478574969272077699629711360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1397811285273 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-801211970279 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P02LogValue.hi) - (1 : Rat)) = N3.frac (-801211970279) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (148145120926130082389 : Int) * (-801211970279 : Int) * (174478574969272077699629711360000 : Int) = (-118695644224445396525543289316531 : Int) * 79343669753721805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P02LogValue.hi) - (1 : Rat))) = N3.frac (-118695644224445396525543289316531) (174478574969272077699629711360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4468929561250000 : Int) * (1562510779497 : Int) * (1090491093557950485622685696 : Int) = (436421913266620231605703125 : Int) * 15868733950744361 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G016082Y * q11EdgeS003G016082P02AtanValue.hi) = N3.frac (436421913266620231605703125) (1090491093557950485622685696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-118695644224445396525543289316531 : Int) * 1090491093557950485622685696 + (436421913266620231605703125 : Int) * 174478574969272077699629711360000) * (174478574969272077699629711360000 : Int) = (-48868138101786159468630789316531 : Int) * 174478574969272077699629711360000 * 1090491093557950485622685696 := rfl
  have hBridge77 : ((q11EdgeS003G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P02AtanValue.hi)) = N3.frac (-48868138101786159468630789316531) (174478574969272077699629711360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (174478574969272077699629711360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-307952343608 : Int) * 174478574969272077699629711360000 ≤ (-48868138102171828301708049481309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70148576535439960784569909641216 rfl
  have hInt80 : (-48868138102171828301708049481309 : Int) * 1099511627776 < ((-307952343608 : Int)+1) * 174478574969272077699629711360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104329998433832116915059801718783 rfl
  have hBridge81 : (rdn ((q11EdgeS003G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P02AtanValue.lo))) = N3.frac (-307952343608) 1099511627776 := root129_rdn_cert (-307952343608 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (174478574969272077699629711360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-307952343605 : Int)-1) * 174478574969272077699629711360000 < (-48868138101786159468630789316531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145238793036144560330611248594943 rfl
  have hInt84 : (-48868138101786159468630789316531 : Int) * 1099511627776 ≤ (-307952343605 : Int) * 174478574969272077699629711360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29239781933127517369018462765056 rfl
  have hBridge85 : (rup ((q11EdgeS003G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P02AtanValue.hi))) = N3.frac (-307952343605) 1099511627776 := root129_rup_cert (-307952343605 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G016082P02.g.lo = N3.frac (-38494042951) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-307952343608 : Int) * 137438953472 = (-38494042951 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P02AtanValue.lo))) = q11EdgeS003G016082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G016082P02.g.hi = N3.frac (-307952343605) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-307952343605 : Int) * 1099511627776 = (-307952343605 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P02AtanValue.hi))) = q11EdgeS003G016082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G016082P02.l.lo = N3.frac (1397811285271) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1397811285271 : Int) * 2199023255552 = (1397811285271 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P02LogValue.lo) = q11EdgeS003G016082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G016082P02.l.hi = N3.frac (1397811285273) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1397811285273 : Int) * 2199023255552 = (1397811285273 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P02LogValue.hi) = q11EdgeS003G016082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G016082P02.a.lo = N3.frac (1562510779495) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1562510779495 : Int) * 1099511627776 = (1562510779495 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G016082P02AtanValue.lo = q11EdgeS003G016082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G016082P02.a.hi = N3.frac (1562510779497) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1562510779497 : Int) * 1099511627776 = (1562510779497 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G016082P02AtanValue.hi = q11EdgeS003G016082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G016082P02_exact : edge (q11EdgeS003G016082X - pinnedEdge 2) q11EdgeS003G016082Y = q11EdgeS003G016082P02 := by
  rw [q11EdgeS003G016082P02U_exact]
  exact q11EdgeS003G016082P02AtU_exact

end Li2Lean.P0.Q11Data
end
