/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G001.Coordinates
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
def q11EdgeS004G001082P04U : Rat := ((7977050433128166808979 : Rat) / 5338757572619232605000)
def q11EdgeS004G001082P04LogArgument : Rat := ((72515726545532862206543247206737859475022441 : Rat) / 28502332419199200701929519139095086025000000)
def q11EdgeS004G001082P04AtanArgument : Rat := ((7977050433128166808979 : Rat) / 2980334365950000000000)
theorem q11EdgeS004G001082P04U_exact : q11EdgeS004G001082X - pinnedEdge 4 = q11EdgeS004G001082P04U := by
  have hBridge1 : q11EdgeS004G001082X = N3.frac (11981118612592591262729) (5338757572619232605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11981118612592591262729 : Int) * 32 - (24 : Int) * 5338757572619232605000) * (5338757572619232605000 : Int) = (7977050433128166808979 : Int) * 5338757572619232605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G001082X - pinnedEdge 4) = N3.frac (7977050433128166808979) (5338757572619232605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G001082P04U = N3.frac (7977050433128166808979) (5338757572619232605000) := rfl
  have hInt9 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7977050433128166808979 : Int) * 5338757572619232605000 = (7977050433128166808979 : Int) * 5338757572619232605000 := rfl
  have hBridge12 : (q11EdgeS004G001082X - pinnedEdge 4) = q11EdgeS004G001082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G001082P04LogArgument_exact : q11EdgeS004G001082P04U ^ 2 + q11EdgeS004G001082Y ^ 2 = q11EdgeS004G001082P04LogArgument := by
  have hBridge1 : q11EdgeS004G001082P04U = N3.frac (7977050433128166808979) (5338757572619232605000) := rfl
  have hInt2 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7977050433128166808979 : Int) * (7977050433128166808979 : Int) * (28502332419199200701929519139095086025000000 : Int) = (63633333612670273687140747206737859475022441 : Int) * 5338757572619232605000 * 5338757572619232605000 := rfl
  have hBridge6 : (q11EdgeS004G001082P04U * q11EdgeS004G001082P04U) = N3.frac (63633333612670273687140747206737859475022441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P04U ^ 2) = (q11EdgeS004G001082P04U * q11EdgeS004G001082P04U) := pow_two q11EdgeS004G001082P04U
  have hBridge8 : (q11EdgeS004G001082P04U ^ 2) = N3.frac (63633333612670273687140747206737859475022441) (28502332419199200701929519139095086025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt10 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (596066873190000000 : Int) * (596066873190000000 : Int) * (1140093296767968028077180765563803441 : Int) = (355295717314503540776100000000000000 : Int) * 1067751514523846521 * 1067751514523846521 := rfl
  have hBridge14 : (q11EdgeS004G001082Y * q11EdgeS004G001082Y) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G001082Y ^ 2) = (q11EdgeS004G001082Y * q11EdgeS004G001082Y) := pow_two q11EdgeS004G001082Y
  have hBridge16 : (q11EdgeS004G001082Y ^ 2) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := hBridge15.trans hBridge14
  have hInt17 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((63633333612670273687140747206737859475022441 : Int) * 1140093296767968028077180765563803441 + (355295717314503540776100000000000000 : Int) * 28502332419199200701929519139095086025000000) * (28502332419199200701929519139095086025000000 : Int) = (72515726545532862206543247206737859475022441 : Int) * 28502332419199200701929519139095086025000000 * 1140093296767968028077180765563803441 := rfl
  have hBridge21 : ((q11EdgeS004G001082P04U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = N3.frac (72515726545532862206543247206737859475022441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G001082P04LogArgument = N3.frac (72515726545532862206543247206737859475022441) (28502332419199200701929519139095086025000000) := rfl
  have hInt23 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72515726545532862206543247206737859475022441 : Int) * 28502332419199200701929519139095086025000000 = (72515726545532862206543247206737859475022441 : Int) * 28502332419199200701929519139095086025000000 := rfl
  have hBridge26 : ((q11EdgeS004G001082P04U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = q11EdgeS004G001082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G001082P04AtanArgument_exact : q11EdgeS004G001082P04U / q11EdgeS004G001082Y = q11EdgeS004G001082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G001082P04U = N3.frac (7977050433128166808979) (5338757572619232605000) := rfl
  have hBridge2 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (596066873190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7977050433128166808979 : Int) * 1067751514523846521 * (2980334365950000000000 : Int) = (7977050433128166808979 : Int) * 5338757572619232605000 * (596066873190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G001082P04U / q11EdgeS004G001082Y) = N3.frac (7977050433128166808979) (2980334365950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G001082P04AtanArgument = N3.frac (7977050433128166808979) (2980334365950000000000) := rfl
  have hInt10 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7977050433128166808979 : Int) * 2980334365950000000000 = (7977050433128166808979 : Int) * 2980334365950000000000 := rfl
  have hBridge13 : (q11EdgeS004G001082P04U / q11EdgeS004G001082Y) = q11EdgeS004G001082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G001082P04LogK : Int := 1
def q11EdgeS004G001082P04LogDown : Rat := ((1398690524003 : Rat) / 1099511627776)
def q11EdgeS004G001082P04LogUp : Rat := ((349672631001 : Rat) / 274877906944)
def q11EdgeS004G001082P04LogY : Rat := ((299178896227 : Rat) / 2498202151779)
theorem q11EdgeS004G001082P04LogK_exact : logRed q11EdgeS004G001082P04LogArgument = q11EdgeS004G001082P04LogK := by
  have hBridge1 : q11EdgeS004G001082P04LogArgument = N3.frac (72515726545532862206543247206737859475022441) (28502332419199200701929519139095086025000000) := rfl
  have hInt2 : (28502332419199200701929519139095086025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12945660164552482397504644400218825947692839 : Int) * 72515726545532862206543247206737859475022441 + (32936390560504914892878888952491810023670548 : Int) * 28502332419199200701929519139095086025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G001082P04LogArgument.num = (72515726545532862206543247206737859475022441 : Int) ∧ q11EdgeS004G001082P04LogArgument.den = (28502332419199200701929519139095086025000000 : Nat) := N3.canonical hInt2 (-12945660164552482397504644400218825947692839) (32936390560504914892878888952491810023670548) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 72515726545532862206543247206737859475022441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (72515726545532862206543247206737859475022441 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 72515726545532862206543247206737859475022441 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 28502332419199200701929519139095086025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28502332419199200701929519139095086025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28502332419199200701929519139095086025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (57004664838398401403859038278190172050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72515726545532862206543247206737859475022441 : Int) * 1 * (57004664838398401403859038278190172050000000 : Int) = (72515726545532862206543247206737859475022441 : Int) * 28502332419199200701929519139095086025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G001082P04LogArgument / pow2z (1 : Int)) = N3.frac (72515726545532862206543247206737859475022441) (57004664838398401403859038278190172050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (57004664838398401403859038278190172050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57004664838398401403859038278190172049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (72515726545532862206543247206737859475022441 : Int) * 3 ≤ (4 : Int) * 57004664838398401403859038278190172050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10471479716995018995806411492547109774932677 rfl
  have hBridge42 : (q11EdgeS004G001082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (57004664838398401403859038278190172050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57004664838398401403859038278190172049999999 rfl
  have hInt45 : (2 : Int) * 57004664838398401403859038278190172050000000 ≤ (72515726545532862206543247206737859475022441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103537849959801783811911665063833234325067323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G001082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G001082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G001082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 72515726545532862206543247206737859475022441 : Int) - (Nat.log2 28502332419199200701929519139095086025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G001082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G001082P04LogDown_exact : rdn (q11EdgeS004G001082P04LogArgument / pow2z q11EdgeS004G001082P04LogK) = q11EdgeS004G001082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G001082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G001082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P04LogArgument = N3.frac (72515726545532862206543247206737859475022441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57004664838398401403859038278190172050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72515726545532862206543247206737859475022441 : Int) * 1 * (57004664838398401403859038278190172050000000 : Int) = (72515726545532862206543247206737859475022441 : Int) * 28502332419199200701929519139095086025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P04LogArgument / pow2z q11EdgeS004G001082P04LogK) = N3.frac (72515726545532862206543247206737859475022441) (57004664838398401403859038278190172050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (57004664838398401403859038278190172050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1398690524003 : Int) * 57004664838398401403859038278190172050000000 ≤ (72515726545532862206543247206737859475022441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3281331175547778751662435208644201888921216 rfl
  have hInt18 : (72515726545532862206543247206737859475022441 : Int) * 1099511627776 < ((1398690524003 : Int)+1) * 57004664838398401403859038278190172050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53723333662850622652196603069545970161078783 rfl
  have hBridge19 : (rdn (q11EdgeS004G001082P04LogArgument / pow2z q11EdgeS004G001082P04LogK)) = N3.frac (1398690524003) 1099511627776 := root129_rdn_cert (1398690524003 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082P04LogDown = N3.frac (1398690524003) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1398690524003 : Int) * 1099511627776 = (1398690524003 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G001082P04LogArgument / pow2z q11EdgeS004G001082P04LogK)) = q11EdgeS004G001082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082P04LogUp_exact : rup (q11EdgeS004G001082P04LogArgument / pow2z q11EdgeS004G001082P04LogK) = q11EdgeS004G001082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G001082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G001082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P04LogArgument = N3.frac (72515726545532862206543247206737859475022441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57004664838398401403859038278190172050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72515726545532862206543247206737859475022441 : Int) * 1 * (57004664838398401403859038278190172050000000 : Int) = (72515726545532862206543247206737859475022441 : Int) * 28502332419199200701929519139095086025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P04LogArgument / pow2z q11EdgeS004G001082P04LogK) = N3.frac (72515726545532862206543247206737859475022441) (57004664838398401403859038278190172050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (57004664838398401403859038278190172050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1398690524004 : Int)-1) * 57004664838398401403859038278190172050000000 < (72515726545532862206543247206737859475022441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3281331175547778751662435208644201888921215 rfl
  have hInt18 : (72515726545532862206543247206737859475022441 : Int) * 1099511627776 ≤ (1398690524004 : Int) * 57004664838398401403859038278190172050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53723333662850622652196603069545970161078784 rfl
  have hBridge19 : (rup (q11EdgeS004G001082P04LogArgument / pow2z q11EdgeS004G001082P04LogK)) = N3.frac (1398690524004) 1099511627776 := root129_rup_cert (1398690524004 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082P04LogUp = N3.frac (349672631001) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1398690524004 : Int) * 274877906944 = (349672631001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G001082P04LogArgument / pow2z q11EdgeS004G001082P04LogK)) = q11EdgeS004G001082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082P04LogY_exact : logCoordinate q11EdgeS004G001082P04LogDown = q11EdgeS004G001082P04LogY := by
  have hBridge1 : q11EdgeS004G001082P04LogDown = N3.frac (1398690524003) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1398690524003 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (299178896227 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G001082P04LogDown - (1 : Rat)) = N3.frac (299178896227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1398690524003 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2498202151779 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G001082P04LogDown + (1 : Rat)) = N3.frac (2498202151779) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (299178896227 : Int) * 1099511627776 * (2498202151779 : Int) = (299178896227 : Int) * 1099511627776 * (2498202151779 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G001082P04LogDown - (1 : Rat)) / (q11EdgeS004G001082P04LogDown + (1 : Rat))) = N3.frac (299178896227) (2498202151779) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G001082P04LogDown = ((q11EdgeS004G001082P04LogDown - (1 : Rat)) / (q11EdgeS004G001082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G001082P04LogDown = N3.frac (299178896227) (2498202151779) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G001082P04LogY = N3.frac (299178896227) (2498202151779) := rfl
  have hInt23 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (299178896227 : Int) * 2498202151779 = (299178896227 : Int) * 2498202151779 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G001082P04LogDown = q11EdgeS004G001082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G001082P04LogH0 : Rat := ((135663171944494414912787293025137029469061901581181784804848100985751529388048932983239938788088805669034064808567606320807556 : Rat) / 135012116749649675590746803755021319370574562200814952489211473512347677834114859027162035576232247259714609727672173027991755)
def q11EdgeS004G001082P04LogH1 : Rat := ((7273708584052093082011790383178321228969783260385157439187930142063269413250514153935283137967286769 : Rat) / 21633041832790683206971976091236860589769493893144996240957487215837965898482759256321003313151805555)
def q11EdgeS004G001082P04LogH2 : Rat := ((700436066273381603843445238609861876090999127172817742566482383550147915296 : Rat) / 3466270363030109304070554176625804411589177936343307521913273588586714907355)
def q11EdgeS004G001082P04LogH3 : Rat := ((16047711285474107412054902659740178598018953909285 : Rat) / 111080358670678309208151810819029006237175876835431)
def q11EdgeS004G001082P04LogH4 : Rat := ((857490444570542439444852 : Rat) / 7627905989187275920168139)
def q11EdgeS004G001082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082P04LogP1 : Rat := ((89508011947606034835529 : Rat) / 6241013991153225752864841)
def q11EdgeS004G001082P04LogP2 : Rat := ((8011684202812784677407023102351800662080709841 : Rat) / 38950255637770316215845440157321859329918813955281)
def q11EdgeS004G001082P04LogP3 : Rat := ((717109925345813261627848298268160834026505963173809546722414006740889 : Rat) / 243089090394319353791960942256874595098461829301998189848463342576211175321)
def q11EdgeS004G001082P04LogP4 : Rat := ((64187083765599925123879645557749539432009087253014659953751065007531919358993943562434245281 : Rat) / 1517122414247658302826606115489338275126691779519259476638577025526298907166323376417317115467788961)
def q11EdgeS004G001082P04LogP5 : Rat := ((5745258260573307454363496266183636369859998533656454722177906944012638072397118676181953752707443318288748079388649 : Rat) / 9468382213611795431039386237365131488326008258238970694048596843723083900054808295411363533917586171460505097784801744820201)
def q11EdgeS004G001082P04LogP6 : Rat := ((514246645029477869339490154082607547422390465139843677690465331312681791926600515521573732254832744681414526435445710588213217531584510321 : Rat) / 59092305868737565920839422312442045464411527312637686641018503123959414979844882791752487361054403124874895916385426770604070691226484128808199453041)
theorem q11EdgeS004G001082P04LogH6_exact : hsum (q11EdgeS004G001082P04LogY ^ 2) 6 0 = q11EdgeS004G001082P04LogH6 := by
  have hBridge1 : q11EdgeS004G001082P04LogY = N3.frac (299178896227) (2498202151779) := rfl
  have hInt2 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (299178896227 : Int) * (299178896227 : Int) * (6241013991153225752864841 : Int) = (89508011947606034835529 : Int) * 2498202151779 * 2498202151779 := rfl
  have hBridge6 : (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) = N3.frac (89508011947606034835529) (6241013991153225752864841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P04LogY ^ 2) = (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) := pow_two q11EdgeS004G001082P04LogY
  have hBridge8 : (q11EdgeS004G001082P04LogY ^ 2) = N3.frac (89508011947606034835529) (6241013991153225752864841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G001082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G001082P04LogH5_exact : hsum (q11EdgeS004G001082P04LogY ^ 2) 5 1 = q11EdgeS004G001082P04LogH5 := by
  have hBridge1 : q11EdgeS004G001082P04LogY = N3.frac (299178896227) (2498202151779) := rfl
  have hInt2 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (299178896227 : Int) * (299178896227 : Int) * (6241013991153225752864841 : Int) = (89508011947606034835529 : Int) * 2498202151779 * 2498202151779 := rfl
  have hBridge6 : (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) = N3.frac (89508011947606034835529) (6241013991153225752864841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P04LogY ^ 2) = (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) := pow_two q11EdgeS004G001082P04LogY
  have hBridge8 : (q11EdgeS004G001082P04LogY ^ 2) = N3.frac (89508011947606034835529) (6241013991153225752864841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89508011947606034835529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6241013991153225752864841 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G001082P04LogY ^ 2) * q11EdgeS004G001082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082P04LogY ^ 2) * q11EdgeS004G001082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082P04LogY ^ 2) * q11EdgeS004G001082P04LogH6)) = q11EdgeS004G001082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P04LogY ^ 2) 5 0 q11EdgeS004G001082P04LogH6 q11EdgeS004G001082P04LogH5 q11EdgeS004G001082P04LogH6_exact hBridge32
theorem q11EdgeS004G001082P04LogH4_exact : hsum (q11EdgeS004G001082P04LogY ^ 2) 4 2 = q11EdgeS004G001082P04LogH4 := by
  have hBridge1 : q11EdgeS004G001082P04LogY = N3.frac (299178896227) (2498202151779) := rfl
  have hInt2 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (299178896227 : Int) * (299178896227 : Int) * (6241013991153225752864841 : Int) = (89508011947606034835529 : Int) * 2498202151779 * 2498202151779 := rfl
  have hBridge6 : (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) = N3.frac (89508011947606034835529) (6241013991153225752864841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P04LogY ^ 2) = (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) := pow_two q11EdgeS004G001082P04LogY
  have hBridge8 : (q11EdgeS004G001082P04LogY ^ 2) = N3.frac (89508011947606034835529) (6241013991153225752864841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P04LogH4 = N3.frac (857490444570542439444852) (7627905989187275920168139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68651153902685483281513251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89508011947606034835529 : Int) * (1 : Int) * (68651153902685483281513251 : Int) = (89508011947606034835529 : Int) * 6241013991153225752864841 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G001082P04LogY ^ 2) * q11EdgeS004G001082P04LogH5) = N3.frac (89508011947606034835529) (68651153902685483281513251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68651153902685483281513251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7627905989187275920168139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 68651153902685483281513251 + (89508011947606034835529 : Int) * 9) * (7627905989187275920168139 : Int) = (857490444570542439444852 : Int) * 9 * 68651153902685483281513251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082P04LogY ^ 2) * q11EdgeS004G001082P04LogH5)) = N3.frac (857490444570542439444852) (7627905989187275920168139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7627905989187275920168139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7627905989187275920168139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (857490444570542439444852 : Int) * 7627905989187275920168139 = (857490444570542439444852 : Int) * 7627905989187275920168139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082P04LogY ^ 2) * q11EdgeS004G001082P04LogH5)) = q11EdgeS004G001082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P04LogY ^ 2) 4 1 q11EdgeS004G001082P04LogH5 q11EdgeS004G001082P04LogH4 q11EdgeS004G001082P04LogH5_exact hBridge32
theorem q11EdgeS004G001082P04LogH3_exact : hsum (q11EdgeS004G001082P04LogY ^ 2) 3 3 = q11EdgeS004G001082P04LogH3 := by
  have hBridge1 : q11EdgeS004G001082P04LogY = N3.frac (299178896227) (2498202151779) := rfl
  have hInt2 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (299178896227 : Int) * (299178896227 : Int) * (6241013991153225752864841 : Int) = (89508011947606034835529 : Int) * 2498202151779 * 2498202151779 := rfl
  have hBridge6 : (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) = N3.frac (89508011947606034835529) (6241013991153225752864841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P04LogY ^ 2) = (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) := pow_two q11EdgeS004G001082P04LogY
  have hBridge8 : (q11EdgeS004G001082P04LogY ^ 2) = N3.frac (89508011947606034835529) (6241013991153225752864841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P04LogH3 = N3.frac (16047711285474107412054902659740178598018953909285) (111080358670678309208151810819029006237175876835431) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P04LogH4 = N3.frac (857490444570542439444852) (7627905989187275920168139) := rfl
  have hInt19 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7627905989187275920168139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15868622667239758458307401545575572319596553833633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89508011947606034835529 : Int) * (857490444570542439444852 : Int) * (15868622667239758458307401545575572319596553833633 : Int) = (25584088319192707678214444880658039774628582236 : Int) * 6241013991153225752864841 * 7627905989187275920168139 := rfl
  have hBridge23 : ((q11EdgeS004G001082P04LogY ^ 2) * q11EdgeS004G001082P04LogH4) = N3.frac (25584088319192707678214444880658039774628582236) (15868622667239758458307401545575572319596553833633) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15868622667239758458307401545575572319596553833633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (111080358670678309208151810819029006237175876835431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15868622667239758458307401545575572319596553833633 + (25584088319192707678214444880658039774628582236 : Int) * 7) * (111080358670678309208151810819029006237175876835431 : Int) = (16047711285474107412054902659740178598018953909285 : Int) * 7 * 15868622667239758458307401545575572319596553833633 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082P04LogY ^ 2) * q11EdgeS004G001082P04LogH4)) = N3.frac (16047711285474107412054902659740178598018953909285) (111080358670678309208151810819029006237175876835431) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (111080358670678309208151810819029006237175876835431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (111080358670678309208151810819029006237175876835431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16047711285474107412054902659740178598018953909285 : Int) * 111080358670678309208151810819029006237175876835431 = (16047711285474107412054902659740178598018953909285 : Int) * 111080358670678309208151810819029006237175876835431 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082P04LogY ^ 2) * q11EdgeS004G001082P04LogH4)) = q11EdgeS004G001082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P04LogY ^ 2) 3 2 q11EdgeS004G001082P04LogH4 q11EdgeS004G001082P04LogH3 q11EdgeS004G001082P04LogH4_exact hBridge32
theorem q11EdgeS004G001082P04LogH2_exact : hsum (q11EdgeS004G001082P04LogY ^ 2) 2 4 = q11EdgeS004G001082P04LogH2 := by
  have hBridge1 : q11EdgeS004G001082P04LogY = N3.frac (299178896227) (2498202151779) := rfl
  have hInt2 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (299178896227 : Int) * (299178896227 : Int) * (6241013991153225752864841 : Int) = (89508011947606034835529 : Int) * 2498202151779 * 2498202151779 := rfl
  have hBridge6 : (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) = N3.frac (89508011947606034835529) (6241013991153225752864841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P04LogY ^ 2) = (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) := pow_two q11EdgeS004G001082P04LogY
  have hBridge8 : (q11EdgeS004G001082P04LogY ^ 2) = N3.frac (89508011947606034835529) (6241013991153225752864841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P04LogH2 = N3.frac (700436066273381603843445238609861876090999127172817742566482383550147915296) (3466270363030109304070554176625804411589177936343307521913273588586714907355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P04LogH3 = N3.frac (16047711285474107412054902659740178598018953909285) (111080358670678309208151810819029006237175876835431) := rfl
  have hInt19 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (111080358670678309208151810819029006237175876835431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (693254072606021860814110835325160882317835587268661504382654717717342981471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89508011947606034835529 : Int) * (16047711285474107412054902659740178598018953909285 : Int) * (693254072606021860814110835325160882317835587268661504382654717717342981471 : Int) = (1436398733471948605866880656940198754632707980831247636765533166560986765 : Int) * 6241013991153225752864841 * 111080358670678309208151810819029006237175876835431 := rfl
  have hBridge23 : ((q11EdgeS004G001082P04LogY ^ 2) * q11EdgeS004G001082P04LogH3) = N3.frac (1436398733471948605866880656940198754632707980831247636765533166560986765) (693254072606021860814110835325160882317835587268661504382654717717342981471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (693254072606021860814110835325160882317835587268661504382654717717342981471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3466270363030109304070554176625804411589177936343307521913273588586714907355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 693254072606021860814110835325160882317835587268661504382654717717342981471 + (1436398733471948605866880656940198754632707980831247636765533166560986765 : Int) * 5) * (3466270363030109304070554176625804411589177936343307521913273588586714907355 : Int) = (700436066273381603843445238609861876090999127172817742566482383550147915296 : Int) * 5 * 693254072606021860814110835325160882317835587268661504382654717717342981471 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082P04LogY ^ 2) * q11EdgeS004G001082P04LogH3)) = N3.frac (700436066273381603843445238609861876090999127172817742566482383550147915296) (3466270363030109304070554176625804411589177936343307521913273588586714907355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3466270363030109304070554176625804411589177936343307521913273588586714907355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3466270363030109304070554176625804411589177936343307521913273588586714907355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (700436066273381603843445238609861876090999127172817742566482383550147915296 : Int) * 3466270363030109304070554176625804411589177936343307521913273588586714907355 = (700436066273381603843445238609861876090999127172817742566482383550147915296 : Int) * 3466270363030109304070554176625804411589177936343307521913273588586714907355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082P04LogY ^ 2) * q11EdgeS004G001082P04LogH3)) = q11EdgeS004G001082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P04LogY ^ 2) 2 3 q11EdgeS004G001082P04LogH3 q11EdgeS004G001082P04LogH2 q11EdgeS004G001082P04LogH3_exact hBridge32
theorem q11EdgeS004G001082P04LogH1_exact : hsum (q11EdgeS004G001082P04LogY ^ 2) 1 5 = q11EdgeS004G001082P04LogH1 := by
  have hBridge1 : q11EdgeS004G001082P04LogY = N3.frac (299178896227) (2498202151779) := rfl
  have hInt2 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (299178896227 : Int) * (299178896227 : Int) * (6241013991153225752864841 : Int) = (89508011947606034835529 : Int) * 2498202151779 * 2498202151779 := rfl
  have hBridge6 : (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) = N3.frac (89508011947606034835529) (6241013991153225752864841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P04LogY ^ 2) = (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) := pow_two q11EdgeS004G001082P04LogY
  have hBridge8 : (q11EdgeS004G001082P04LogY ^ 2) = N3.frac (89508011947606034835529) (6241013991153225752864841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P04LogH1 = N3.frac (7273708584052093082011790383178321228969783260385157439187930142063269413250514153935283137967286769) (21633041832790683206971976091236860589769493893144996240957487215837965898482759256321003313151805555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P04LogH2 = N3.frac (700436066273381603843445238609861876090999127172817742566482383550147915296) (3466270363030109304070554176625804411589177936343307521913273588586714907355) := rfl
  have hInt19 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3466270363030109304070554176625804411589177936343307521913273588586714907355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21633041832790683206971976091236860589769493893144996240957487215837965898482759256321003313151805555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89508011947606034835529 : Int) * (700436066273381603843445238609861876090999127172817742566482383550147915296 : Int) * (21633041832790683206971976091236860589769493893144996240957487215837965898482759256321003313151805555 : Int) = (62694639788532013021131686099367699046618629336825358868767736783947447089594401828282033583351584 : Int) * 6241013991153225752864841 * 3466270363030109304070554176625804411589177936343307521913273588586714907355 := rfl
  have hBridge23 : ((q11EdgeS004G001082P04LogY ^ 2) * q11EdgeS004G001082P04LogH2) = N3.frac (62694639788532013021131686099367699046618629336825358868767736783947447089594401828282033583351584) (21633041832790683206971976091236860589769493893144996240957487215837965898482759256321003313151805555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21633041832790683206971976091236860589769493893144996240957487215837965898482759256321003313151805555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21633041832790683206971976091236860589769493893144996240957487215837965898482759256321003313151805555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21633041832790683206971976091236860589769493893144996240957487215837965898482759256321003313151805555 + (62694639788532013021131686099367699046618629336825358868767736783947447089594401828282033583351584 : Int) * 3) * (21633041832790683206971976091236860589769493893144996240957487215837965898482759256321003313151805555 : Int) = (7273708584052093082011790383178321228969783260385157439187930142063269413250514153935283137967286769 : Int) * 3 * 21633041832790683206971976091236860589769493893144996240957487215837965898482759256321003313151805555 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082P04LogY ^ 2) * q11EdgeS004G001082P04LogH2)) = N3.frac (7273708584052093082011790383178321228969783260385157439187930142063269413250514153935283137967286769) (21633041832790683206971976091236860589769493893144996240957487215837965898482759256321003313151805555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21633041832790683206971976091236860589769493893144996240957487215837965898482759256321003313151805555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21633041832790683206971976091236860589769493893144996240957487215837965898482759256321003313151805555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7273708584052093082011790383178321228969783260385157439187930142063269413250514153935283137967286769 : Int) * 21633041832790683206971976091236860589769493893144996240957487215837965898482759256321003313151805555 = (7273708584052093082011790383178321228969783260385157439187930142063269413250514153935283137967286769 : Int) * 21633041832790683206971976091236860589769493893144996240957487215837965898482759256321003313151805555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082P04LogY ^ 2) * q11EdgeS004G001082P04LogH2)) = q11EdgeS004G001082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P04LogY ^ 2) 1 4 q11EdgeS004G001082P04LogH2 q11EdgeS004G001082P04LogH1 q11EdgeS004G001082P04LogH2_exact hBridge32
theorem q11EdgeS004G001082P04LogH0_exact : hsum (q11EdgeS004G001082P04LogY ^ 2) 0 6 = q11EdgeS004G001082P04LogH0 := by
  have hBridge1 : q11EdgeS004G001082P04LogY = N3.frac (299178896227) (2498202151779) := rfl
  have hInt2 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (299178896227 : Int) * (299178896227 : Int) * (6241013991153225752864841 : Int) = (89508011947606034835529 : Int) * 2498202151779 * 2498202151779 := rfl
  have hBridge6 : (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) = N3.frac (89508011947606034835529) (6241013991153225752864841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P04LogY ^ 2) = (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) := pow_two q11EdgeS004G001082P04LogY
  have hBridge8 : (q11EdgeS004G001082P04LogY ^ 2) = N3.frac (89508011947606034835529) (6241013991153225752864841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P04LogH0 = N3.frac (135663171944494414912787293025137029469061901581181784804848100985751529388048932983239938788088805669034064808567606320807556) (135012116749649675590746803755021319370574562200814952489211473512347677834114859027162035576232247259714609727672173027991755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P04LogH1 = N3.frac (7273708584052093082011790383178321228969783260385157439187930142063269413250514153935283137967286769) (21633041832790683206971976091236860589769493893144996240957487215837965898482759256321003313151805555) := rfl
  have hInt19 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21633041832790683206971976091236860589769493893144996240957487215837965898482759256321003313151805555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (135012116749649675590746803755021319370574562200814952489211473512347677834114859027162035576232247259714609727672173027991755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89508011947606034835529 : Int) * (7273708584052093082011790383178321228969783260385157439187930142063269413250514153935283137967286769 : Int) * (135012116749649675590746803755021319370574562200814952489211473512347677834114859027162035576232247259714609727672173027991755 : Int) = (651055194844739322040489270115710098487339380366832315636627473403851553934073956077903211856558409319455080895433292815801 : Int) * 6241013991153225752864841 * 21633041832790683206971976091236860589769493893144996240957487215837965898482759256321003313151805555 := rfl
  have hBridge23 : ((q11EdgeS004G001082P04LogY ^ 2) * q11EdgeS004G001082P04LogH1) = N3.frac (651055194844739322040489270115710098487339380366832315636627473403851553934073956077903211856558409319455080895433292815801) (135012116749649675590746803755021319370574562200814952489211473512347677834114859027162035576232247259714609727672173027991755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (135012116749649675590746803755021319370574562200814952489211473512347677834114859027162035576232247259714609727672173027991755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (135012116749649675590746803755021319370574562200814952489211473512347677834114859027162035576232247259714609727672173027991755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 135012116749649675590746803755021319370574562200814952489211473512347677834114859027162035576232247259714609727672173027991755 + (651055194844739322040489270115710098487339380366832315636627473403851553934073956077903211856558409319455080895433292815801 : Int) * 1) * (135012116749649675590746803755021319370574562200814952489211473512347677834114859027162035576232247259714609727672173027991755 : Int) = (135663171944494414912787293025137029469061901581181784804848100985751529388048932983239938788088805669034064808567606320807556 : Int) * 1 * 135012116749649675590746803755021319370574562200814952489211473512347677834114859027162035576232247259714609727672173027991755 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082P04LogY ^ 2) * q11EdgeS004G001082P04LogH1)) = N3.frac (135663171944494414912787293025137029469061901581181784804848100985751529388048932983239938788088805669034064808567606320807556) (135012116749649675590746803755021319370574562200814952489211473512347677834114859027162035576232247259714609727672173027991755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (135012116749649675590746803755021319370574562200814952489211473512347677834114859027162035576232247259714609727672173027991755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (135012116749649675590746803755021319370574562200814952489211473512347677834114859027162035576232247259714609727672173027991755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (135663171944494414912787293025137029469061901581181784804848100985751529388048932983239938788088805669034064808567606320807556 : Int) * 135012116749649675590746803755021319370574562200814952489211473512347677834114859027162035576232247259714609727672173027991755 = (135663171944494414912787293025137029469061901581181784804848100985751529388048932983239938788088805669034064808567606320807556 : Int) * 135012116749649675590746803755021319370574562200814952489211473512347677834114859027162035576232247259714609727672173027991755 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082P04LogY ^ 2) * q11EdgeS004G001082P04LogH1)) = q11EdgeS004G001082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P04LogY ^ 2) 0 5 q11EdgeS004G001082P04LogH1 q11EdgeS004G001082P04LogH0 q11EdgeS004G001082P04LogH1_exact hBridge32
theorem q11EdgeS004G001082P04LogP0_exact : (q11EdgeS004G001082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G001082P04LogP0 := by
  have hBridge1 : q11EdgeS004G001082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G001082P04LogP1_exact : (q11EdgeS004G001082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G001082P04LogP1 := by
  have hBridge1 : q11EdgeS004G001082P04LogP1 = N3.frac (89508011947606034835529) (6241013991153225752864841) := rfl
  have hBridge2 : q11EdgeS004G001082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082P04LogY = N3.frac (299178896227) (2498202151779) := rfl
  have hInt4 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (299178896227 : Int) * (299178896227 : Int) * (6241013991153225752864841 : Int) = (89508011947606034835529 : Int) * 2498202151779 * 2498202151779 := rfl
  have hBridge8 : (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) = N3.frac (89508011947606034835529) (6241013991153225752864841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P04LogY ^ 2) = (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) := pow_two q11EdgeS004G001082P04LogY
  have hBridge10 : (q11EdgeS004G001082P04LogY ^ 2) = N3.frac (89508011947606034835529) (6241013991153225752864841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (89508011947606034835529 : Int) * (6241013991153225752864841 : Int) = (89508011947606034835529 : Int) * 1 * 6241013991153225752864841 := rfl
  have hBridge15 : (q11EdgeS004G001082P04LogP0 * (q11EdgeS004G001082P04LogY ^ 2)) = N3.frac (89508011947606034835529) (6241013991153225752864841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89508011947606034835529 : Int) * 6241013991153225752864841 = (89508011947606034835529 : Int) * 6241013991153225752864841 := rfl
  have hBridge19 : (q11EdgeS004G001082P04LogP0 * (q11EdgeS004G001082P04LogY ^ 2)) = q11EdgeS004G001082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P04LogY ^ 2) 0 q11EdgeS004G001082P04LogP0 q11EdgeS004G001082P04LogP1 q11EdgeS004G001082P04LogP0_exact hBridge19
theorem q11EdgeS004G001082P04LogP2_exact : (q11EdgeS004G001082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G001082P04LogP2 := by
  have hBridge1 : q11EdgeS004G001082P04LogP2 = N3.frac (8011684202812784677407023102351800662080709841) (38950255637770316215845440157321859329918813955281) := rfl
  have hBridge2 : q11EdgeS004G001082P04LogP1 = N3.frac (89508011947606034835529) (6241013991153225752864841) := rfl
  have hBridge3 : q11EdgeS004G001082P04LogY = N3.frac (299178896227) (2498202151779) := rfl
  have hInt4 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (299178896227 : Int) * (299178896227 : Int) * (6241013991153225752864841 : Int) = (89508011947606034835529 : Int) * 2498202151779 * 2498202151779 := rfl
  have hBridge8 : (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) = N3.frac (89508011947606034835529) (6241013991153225752864841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P04LogY ^ 2) = (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) := pow_two q11EdgeS004G001082P04LogY
  have hBridge10 : (q11EdgeS004G001082P04LogY ^ 2) = N3.frac (89508011947606034835529) (6241013991153225752864841) := hBridge9.trans hBridge8
  have hInt11 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38950255637770316215845440157321859329918813955281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89508011947606034835529 : Int) * (89508011947606034835529 : Int) * (38950255637770316215845440157321859329918813955281 : Int) = (8011684202812784677407023102351800662080709841 : Int) * 6241013991153225752864841 * 6241013991153225752864841 := rfl
  have hBridge15 : (q11EdgeS004G001082P04LogP1 * (q11EdgeS004G001082P04LogY ^ 2)) = N3.frac (8011684202812784677407023102351800662080709841) (38950255637770316215845440157321859329918813955281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38950255637770316215845440157321859329918813955281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38950255637770316215845440157321859329918813955281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8011684202812784677407023102351800662080709841 : Int) * 38950255637770316215845440157321859329918813955281 = (8011684202812784677407023102351800662080709841 : Int) * 38950255637770316215845440157321859329918813955281 := rfl
  have hBridge19 : (q11EdgeS004G001082P04LogP1 * (q11EdgeS004G001082P04LogY ^ 2)) = q11EdgeS004G001082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P04LogY ^ 2) 1 q11EdgeS004G001082P04LogP1 q11EdgeS004G001082P04LogP2 q11EdgeS004G001082P04LogP1_exact hBridge19
theorem q11EdgeS004G001082P04LogP3_exact : (q11EdgeS004G001082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G001082P04LogP3 := by
  have hBridge1 : q11EdgeS004G001082P04LogP3 = N3.frac (717109925345813261627848298268160834026505963173809546722414006740889) (243089090394319353791960942256874595098461829301998189848463342576211175321) := rfl
  have hBridge2 : q11EdgeS004G001082P04LogP2 = N3.frac (8011684202812784677407023102351800662080709841) (38950255637770316215845440157321859329918813955281) := rfl
  have hBridge3 : q11EdgeS004G001082P04LogY = N3.frac (299178896227) (2498202151779) := rfl
  have hInt4 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (299178896227 : Int) * (299178896227 : Int) * (6241013991153225752864841 : Int) = (89508011947606034835529 : Int) * 2498202151779 * 2498202151779 := rfl
  have hBridge8 : (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) = N3.frac (89508011947606034835529) (6241013991153225752864841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P04LogY ^ 2) = (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) := pow_two q11EdgeS004G001082P04LogY
  have hBridge10 : (q11EdgeS004G001082P04LogY ^ 2) = N3.frac (89508011947606034835529) (6241013991153225752864841) := hBridge9.trans hBridge8
  have hInt11 : (38950255637770316215845440157321859329918813955281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (243089090394319353791960942256874595098461829301998189848463342576211175321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8011684202812784677407023102351800662080709841 : Int) * (89508011947606034835529 : Int) * (243089090394319353791960942256874595098461829301998189848463342576211175321 : Int) = (717109925345813261627848298268160834026505963173809546722414006740889 : Int) * 38950255637770316215845440157321859329918813955281 * 6241013991153225752864841 := rfl
  have hBridge15 : (q11EdgeS004G001082P04LogP2 * (q11EdgeS004G001082P04LogY ^ 2)) = N3.frac (717109925345813261627848298268160834026505963173809546722414006740889) (243089090394319353791960942256874595098461829301998189848463342576211175321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (243089090394319353791960942256874595098461829301998189848463342576211175321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (243089090394319353791960942256874595098461829301998189848463342576211175321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (717109925345813261627848298268160834026505963173809546722414006740889 : Int) * 243089090394319353791960942256874595098461829301998189848463342576211175321 = (717109925345813261627848298268160834026505963173809546722414006740889 : Int) * 243089090394319353791960942256874595098461829301998189848463342576211175321 := rfl
  have hBridge19 : (q11EdgeS004G001082P04LogP2 * (q11EdgeS004G001082P04LogY ^ 2)) = q11EdgeS004G001082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P04LogY ^ 2) 2 q11EdgeS004G001082P04LogP2 q11EdgeS004G001082P04LogP3 q11EdgeS004G001082P04LogP2_exact hBridge19
theorem q11EdgeS004G001082P04LogP4_exact : (q11EdgeS004G001082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G001082P04LogP4 := by
  have hBridge1 : q11EdgeS004G001082P04LogP4 = N3.frac (64187083765599925123879645557749539432009087253014659953751065007531919358993943562434245281) (1517122414247658302826606115489338275126691779519259476638577025526298907166323376417317115467788961) := rfl
  have hBridge2 : q11EdgeS004G001082P04LogP3 = N3.frac (717109925345813261627848298268160834026505963173809546722414006740889) (243089090394319353791960942256874595098461829301998189848463342576211175321) := rfl
  have hBridge3 : q11EdgeS004G001082P04LogY = N3.frac (299178896227) (2498202151779) := rfl
  have hInt4 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (299178896227 : Int) * (299178896227 : Int) * (6241013991153225752864841 : Int) = (89508011947606034835529 : Int) * 2498202151779 * 2498202151779 := rfl
  have hBridge8 : (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) = N3.frac (89508011947606034835529) (6241013991153225752864841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P04LogY ^ 2) = (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) := pow_two q11EdgeS004G001082P04LogY
  have hBridge10 : (q11EdgeS004G001082P04LogY ^ 2) = N3.frac (89508011947606034835529) (6241013991153225752864841) := hBridge9.trans hBridge8
  have hInt11 : (243089090394319353791960942256874595098461829301998189848463342576211175321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1517122414247658302826606115489338275126691779519259476638577025526298907166323376417317115467788961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (717109925345813261627848298268160834026505963173809546722414006740889 : Int) * (89508011947606034835529 : Int) * (1517122414247658302826606115489338275126691779519259476638577025526298907166323376417317115467788961 : Int) = (64187083765599925123879645557749539432009087253014659953751065007531919358993943562434245281 : Int) * 243089090394319353791960942256874595098461829301998189848463342576211175321 * 6241013991153225752864841 := rfl
  have hBridge15 : (q11EdgeS004G001082P04LogP3 * (q11EdgeS004G001082P04LogY ^ 2)) = N3.frac (64187083765599925123879645557749539432009087253014659953751065007531919358993943562434245281) (1517122414247658302826606115489338275126691779519259476638577025526298907166323376417317115467788961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1517122414247658302826606115489338275126691779519259476638577025526298907166323376417317115467788961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1517122414247658302826606115489338275126691779519259476638577025526298907166323376417317115467788961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64187083765599925123879645557749539432009087253014659953751065007531919358993943562434245281 : Int) * 1517122414247658302826606115489338275126691779519259476638577025526298907166323376417317115467788961 = (64187083765599925123879645557749539432009087253014659953751065007531919358993943562434245281 : Int) * 1517122414247658302826606115489338275126691779519259476638577025526298907166323376417317115467788961 := rfl
  have hBridge19 : (q11EdgeS004G001082P04LogP3 * (q11EdgeS004G001082P04LogY ^ 2)) = q11EdgeS004G001082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P04LogY ^ 2) 3 q11EdgeS004G001082P04LogP3 q11EdgeS004G001082P04LogP4 q11EdgeS004G001082P04LogP3_exact hBridge19
theorem q11EdgeS004G001082P04LogP5_exact : (q11EdgeS004G001082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G001082P04LogP5 := by
  have hBridge1 : q11EdgeS004G001082P04LogP5 = N3.frac (5745258260573307454363496266183636369859998533656454722177906944012638072397118676181953752707443318288748079388649) (9468382213611795431039386237365131488326008258238970694048596843723083900054808295411363533917586171460505097784801744820201) := rfl
  have hBridge2 : q11EdgeS004G001082P04LogP4 = N3.frac (64187083765599925123879645557749539432009087253014659953751065007531919358993943562434245281) (1517122414247658302826606115489338275126691779519259476638577025526298907166323376417317115467788961) := rfl
  have hBridge3 : q11EdgeS004G001082P04LogY = N3.frac (299178896227) (2498202151779) := rfl
  have hInt4 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (299178896227 : Int) * (299178896227 : Int) * (6241013991153225752864841 : Int) = (89508011947606034835529 : Int) * 2498202151779 * 2498202151779 := rfl
  have hBridge8 : (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) = N3.frac (89508011947606034835529) (6241013991153225752864841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P04LogY ^ 2) = (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) := pow_two q11EdgeS004G001082P04LogY
  have hBridge10 : (q11EdgeS004G001082P04LogY ^ 2) = N3.frac (89508011947606034835529) (6241013991153225752864841) := hBridge9.trans hBridge8
  have hInt11 : (1517122414247658302826606115489338275126691779519259476638577025526298907166323376417317115467788961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9468382213611795431039386237365131488326008258238970694048596843723083900054808295411363533917586171460505097784801744820201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64187083765599925123879645557749539432009087253014659953751065007531919358993943562434245281 : Int) * (89508011947606034835529 : Int) * (9468382213611795431039386237365131488326008258238970694048596843723083900054808295411363533917586171460505097784801744820201 : Int) = (5745258260573307454363496266183636369859998533656454722177906944012638072397118676181953752707443318288748079388649 : Int) * 1517122414247658302826606115489338275126691779519259476638577025526298907166323376417317115467788961 * 6241013991153225752864841 := rfl
  have hBridge15 : (q11EdgeS004G001082P04LogP4 * (q11EdgeS004G001082P04LogY ^ 2)) = N3.frac (5745258260573307454363496266183636369859998533656454722177906944012638072397118676181953752707443318288748079388649) (9468382213611795431039386237365131488326008258238970694048596843723083900054808295411363533917586171460505097784801744820201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9468382213611795431039386237365131488326008258238970694048596843723083900054808295411363533917586171460505097784801744820201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9468382213611795431039386237365131488326008258238970694048596843723083900054808295411363533917586171460505097784801744820201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5745258260573307454363496266183636369859998533656454722177906944012638072397118676181953752707443318288748079388649 : Int) * 9468382213611795431039386237365131488326008258238970694048596843723083900054808295411363533917586171460505097784801744820201 = (5745258260573307454363496266183636369859998533656454722177906944012638072397118676181953752707443318288748079388649 : Int) * 9468382213611795431039386237365131488326008258238970694048596843723083900054808295411363533917586171460505097784801744820201 := rfl
  have hBridge19 : (q11EdgeS004G001082P04LogP4 * (q11EdgeS004G001082P04LogY ^ 2)) = q11EdgeS004G001082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P04LogY ^ 2) 4 q11EdgeS004G001082P04LogP4 q11EdgeS004G001082P04LogP5 q11EdgeS004G001082P04LogP4_exact hBridge19
theorem q11EdgeS004G001082P04LogP6_exact : (q11EdgeS004G001082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G001082P04LogP6 := by
  have hBridge1 : q11EdgeS004G001082P04LogP6 = N3.frac (514246645029477869339490154082607547422390465139843677690465331312681791926600515521573732254832744681414526435445710588213217531584510321) (59092305868737565920839422312442045464411527312637686641018503123959414979844882791752487361054403124874895916385426770604070691226484128808199453041) := rfl
  have hBridge2 : q11EdgeS004G001082P04LogP5 = N3.frac (5745258260573307454363496266183636369859998533656454722177906944012638072397118676181953752707443318288748079388649) (9468382213611795431039386237365131488326008258238970694048596843723083900054808295411363533917586171460505097784801744820201) := rfl
  have hBridge3 : q11EdgeS004G001082P04LogY = N3.frac (299178896227) (2498202151779) := rfl
  have hInt4 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (299178896227 : Int) * (299178896227 : Int) * (6241013991153225752864841 : Int) = (89508011947606034835529 : Int) * 2498202151779 * 2498202151779 := rfl
  have hBridge8 : (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) = N3.frac (89508011947606034835529) (6241013991153225752864841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P04LogY ^ 2) = (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) := pow_two q11EdgeS004G001082P04LogY
  have hBridge10 : (q11EdgeS004G001082P04LogY ^ 2) = N3.frac (89508011947606034835529) (6241013991153225752864841) := hBridge9.trans hBridge8
  have hInt11 : (9468382213611795431039386237365131488326008258238970694048596843723083900054808295411363533917586171460505097784801744820201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59092305868737565920839422312442045464411527312637686641018503123959414979844882791752487361054403124874895916385426770604070691226484128808199453041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5745258260573307454363496266183636369859998533656454722177906944012638072397118676181953752707443318288748079388649 : Int) * (89508011947606034835529 : Int) * (59092305868737565920839422312442045464411527312637686641018503123959414979844882791752487361054403124874895916385426770604070691226484128808199453041 : Int) = (514246645029477869339490154082607547422390465139843677690465331312681791926600515521573732254832744681414526435445710588213217531584510321 : Int) * 9468382213611795431039386237365131488326008258238970694048596843723083900054808295411363533917586171460505097784801744820201 * 6241013991153225752864841 := rfl
  have hBridge15 : (q11EdgeS004G001082P04LogP5 * (q11EdgeS004G001082P04LogY ^ 2)) = N3.frac (514246645029477869339490154082607547422390465139843677690465331312681791926600515521573732254832744681414526435445710588213217531584510321) (59092305868737565920839422312442045464411527312637686641018503123959414979844882791752487361054403124874895916385426770604070691226484128808199453041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59092305868737565920839422312442045464411527312637686641018503123959414979844882791752487361054403124874895916385426770604070691226484128808199453041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59092305868737565920839422312442045464411527312637686641018503123959414979844882791752487361054403124874895916385426770604070691226484128808199453041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (514246645029477869339490154082607547422390465139843677690465331312681791926600515521573732254832744681414526435445710588213217531584510321 : Int) * 59092305868737565920839422312442045464411527312637686641018503123959414979844882791752487361054403124874895916385426770604070691226484128808199453041 = (514246645029477869339490154082607547422390465139843677690465331312681791926600515521573732254832744681414526435445710588213217531584510321 : Int) * 59092305868737565920839422312442045464411527312637686641018503123959414979844882791752487361054403124874895916385426770604070691226484128808199453041 := rfl
  have hBridge19 : (q11EdgeS004G001082P04LogP5 * (q11EdgeS004G001082P04LogY ^ 2)) = q11EdgeS004G001082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P04LogY ^ 2) 5 q11EdgeS004G001082P04LogP5 q11EdgeS004G001082P04LogP6 q11EdgeS004G001082P04LogP5_exact hBridge19
def q11EdgeS004G001082P04LogPositive : QI := ⟨((1026743235763 : Rat) / 1099511627776), ((513371617885 : Rat) / 549755813888)⟩
theorem q11EdgeS004G001082P04LogPositive_exact : logPos q11EdgeS004G001082P04LogArgument q11EdgeS004G001082P04LogK = q11EdgeS004G001082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G001082P04LogArgument q11EdgeS004G001082P04LogK q11EdgeS004G001082P04LogDown q11EdgeS004G001082P04LogUp q11EdgeS004G001082P04LogY q11EdgeS004G001082P04LogH0 q11EdgeS004G001082P04LogP6 q11EdgeS004G001082P04LogPositive
    q11EdgeS004G001082P04LogDown_exact q11EdgeS004G001082P04LogUp_exact q11EdgeS004G001082P04LogY_exact q11EdgeS004G001082P04LogH0_exact q11EdgeS004G001082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P04LogDown = N3.frac (1398690524003) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G001082P04LogUp = N3.frac (349672631001) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G001082P04LogY = N3.frac (299178896227) (2498202151779) := rfl
  have hBridge7 : q11EdgeS004G001082P04LogH0 = N3.frac (135663171944494414912787293025137029469061901581181784804848100985751529388048932983239938788088805669034064808567606320807556) (135012116749649675590746803755021319370574562200814952489211473512347677834114859027162035576232247259714609727672173027991755) := rfl
  have hBridge8 : q11EdgeS004G001082P04LogP6 = N3.frac (514246645029477869339490154082607547422390465139843677690465331312681791926600515521573732254832744681414526435445710588213217531584510321) (59092305868737565920839422312442045464411527312637686641018503123959414979844882791752487361054403124874895916385426770604070691226484128808199453041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1398690524003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1398690524002 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G001082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2498202151779 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2498202151778 rfl
  have hInt15 : (0 : Int) * 2498202151779 ≤ (299178896227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 299178896227 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G001082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (135012116749649675590746803755021319370574562200814952489211473512347677834114859027162035576232247259714609727672173027991755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (337287560580212387005232958122360897227588945185636792215945755411522231691159603035493439884241150293667814283113827859229808340070582145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (299178896227 : Int) * (135663171944494414912787293025137029469061901581181784804848100985751529388048932983239938788088805669034064808567606320807556 : Int) * (337287560580212387005232958122360897227588945185636792215945755411522231691159603035493439884241150293667814283113827859229808340070582145 : Int) = (40587558041007552363173870795291712241979511560195672412152295451314173216393632534990819176923452934916311782690440511966673067361491212 : Int) * 2498202151779 * 135012116749649675590746803755021319370574562200814952489211473512347677834114859027162035576232247259714609727672173027991755 := rfl
  have hBridge21 : (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogH0) = N3.frac (40587558041007552363173870795291712241979511560195672412152295451314173216393632534990819176923452934916311782690440511966673067361491212) (337287560580212387005232958122360897227588945185636792215945755411522231691159603035493439884241150293667814283113827859229808340070582145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (337287560580212387005232958122360897227588945185636792215945755411522231691159603035493439884241150293667814283113827859229808340070582145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (337287560580212387005232958122360897227588945185636792215945755411522231691159603035493439884241150293667814283113827859229808340070582145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (40587558041007552363173870795291712241979511560195672412152295451314173216393632534990819176923452934916311782690440511966673067361491212 : Int) * (337287560580212387005232958122360897227588945185636792215945755411522231691159603035493439884241150293667814283113827859229808340070582145 : Int) = (81175116082015104726347741590583424483959023120391344824304590902628346432787265069981638353846905869832623565380881023933346134722982424 : Int) * 1 * 337287560580212387005232958122360897227588945185636792215945755411522231691159603035493439884241150293667814283113827859229808340070582145 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogH0)) = N3.frac (81175116082015104726347741590583424483959023120391344824304590902628346432787265069981638353846905869832623565380881023933346134722982424) (337287560580212387005232958122360897227588945185636792215945755411522231691159603035493439884241150293667814283113827859229808340070582145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (59092305868737565920839422312442045464411527312637686641018503123959414979844882791752487361054403124874895916385426770604070691226484128808199453041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (147624525674863017109691904398874022023425024898403298026801147228429044072914492105998112679761611168844966618492733222240320424478630547221436076365637065109939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (299178896227 : Int) * (514246645029477869339490154082607547422390465139843677690465331312681791926600515521573732254832744681414526435445710588213217531584510321 : Int) * (147624525674863017109691904398874022023425024898403298026801147228429044072914492105998112679761611168844966618492733222240320424478630547221436076365637065109939 : Int) = (153851743648357064827112389841368683815850338306347552690757762384137999515880822034113610421997688440282502780000560462563317337231699308207069458867 : Int) * 2498202151779 * 59092305868737565920839422312442045464411527312637686641018503123959414979844882791752487361054403124874895916385426770604070691226484128808199453041 := rfl
  have hBridge31 : (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogP6) = N3.frac (153851743648357064827112389841368683815850338306347552690757762384137999515880822034113610421997688440282502780000560462563317337231699308207069458867) (147624525674863017109691904398874022023425024898403298026801147228429044072914492105998112679761611168844966618492733222240320424478630547221436076365637065109939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2498202151779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (299178896227 : Int) * (299178896227 : Int) * (6241013991153225752864841 : Int) = (89508011947606034835529 : Int) * 2498202151779 * 2498202151779 := rfl
  have hBridge36 : (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) = N3.frac (89508011947606034835529) (6241013991153225752864841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G001082P04LogY ^ 2) = (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogY) := pow_two q11EdgeS004G001082P04LogY
  have hBridge38 : (q11EdgeS004G001082P04LogY ^ 2) = N3.frac (89508011947606034835529) (6241013991153225752864841) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6241013991153225752864841 - (89508011947606034835529 : Int) * 1) * (6241013991153225752864841 : Int) = (6151505979205619718029312 : Int) * 1 * 6241013991153225752864841 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G001082P04LogY ^ 2)) = N3.frac (6151505979205619718029312) (6241013991153225752864841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (147624525674863017109691904398874022023425024898403298026801147228429044072914492105998112679761611168844966618492733222240320424478630547221436076365637065109939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6241013991153225752864841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (145507309173410552942997287212556006600834561231918572210018031690082033089737839043388142583550734392001811717277857338647775190789239066094066904002602255515648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6151505979205619718029312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (153851743648357064827112389841368683815850338306347552690757762384137999515880822034113610421997688440282502780000560462563317337231699308207069458867 : Int) * 6241013991153225752864841 * (145507309173410552942997287212556006600834561231918572210018031690082033089737839043388142583550734392001811717277857338647775190789239066094066904002602255515648 : Int) = (153851743648357064827112389841368683815850338306347552690757762384137999515880822034113610421997688440282502780000560462563317337231699308207069458867 : Int) * 147624525674863017109691904398874022023425024898403298026801147228429044072914492105998112679761611168844966618492733222240320424478630547221436076365637065109939 * (6151505979205619718029312 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogP6) / ((1 : Rat) - (q11EdgeS004G001082P04LogY ^ 2))) = N3.frac (153851743648357064827112389841368683815850338306347552690757762384137999515880822034113610421997688440282502780000560462563317337231699308207069458867) (145507309173410552942997287212556006600834561231918572210018031690082033089737839043388142583550734392001811717277857338647775190789239066094066904002602255515648) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (145507309173410552942997287212556006600834561231918572210018031690082033089737839043388142583550734392001811717277857338647775190789239066094066904002602255515648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (72753654586705276471498643606278003300417280615959286105009015845041016544868919521694071291775367196000905858638928669323887595394619533047033452001301127757824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (153851743648357064827112389841368683815850338306347552690757762384137999515880822034113610421997688440282502780000560462563317337231699308207069458867 : Int) * (72753654586705276471498643606278003300417280615959286105009015845041016544868919521694071291775367196000905858638928669323887595394619533047033452001301127757824 : Int) = (153851743648357064827112389841368683815850338306347552690757762384137999515880822034113610421997688440282502780000560462563317337231699308207069458867 : Int) * 1 * 145507309173410552942997287212556006600834561231918572210018031690082033089737839043388142583550734392001811717277857338647775190789239066094066904002602255515648 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogP6) / ((1 : Rat) - (q11EdgeS004G001082P04LogY ^ 2)))) = N3.frac (153851743648357064827112389841368683815850338306347552690757762384137999515880822034113610421997688440282502780000560462563317337231699308207069458867) (72753654586705276471498643606278003300417280615959286105009015845041016544868919521694071291775367196000905858638928669323887595394619533047033452001301127757824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G001082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G001082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G001082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G001082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((349672631001 : Int) * 1099511627776 - (1398690524003 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G001082P04LogUp - q11EdgeS004G001082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1398690524003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1398690524003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1398690524003 : Int) = (1 : Int) * 1099511627776 * (1398690524003 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G001082P04LogUp - q11EdgeS004G001082P04LogDown) / q11EdgeS004G001082P04LogDown) = N3.frac (1) (1398690524003) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (337287560580212387005232958122360897227588945185636792215945755411522231691159603035493439884241150293667814283113827859229808340070582145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (72753654586705276471498643606278003300417280615959286105009015845041016544868919521694071291775367196000905858638928669323887595394619533047033452001301127757824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (28010157015881531441526977788417031270660653037144325150428471100340791369774534015852217447333516370460348755575987537689696724226928520223107879020500934186762240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((81175116082015104726347741590583424483959023120391344824304590902628346432787265069981638353846905869832623565380881023933346134722982424 : Int) * 72753654586705276471498643606278003300417280615959286105009015845041016544868919521694071291775367196000905858638928669323887595394619533047033452001301127757824 - (153851743648357064827112389841368683815850338306347552690757762384137999515880822034113610421997688440282502780000560462563317337231699308207069458867 : Int) * 337287560580212387005232958122360897227588945185636792215945755411522231691159603035493439884241150293667814283113827859229808340070582145) * (28010157015881531441526977788417031270660653037144325150428471100340791369774534015852217447333516370460348755575987537689696724226928520223107879020500934186762240 : Int) = (6741214361147320448920351273674713531729226573689549916737217626836675478544874936794086741286886131230594586016396966487582785571645960951950085158918570911302093 : Int) * 337287560580212387005232958122360897227588945185636792215945755411522231691159603035493439884241150293667814283113827859229808340070582145 * 72753654586705276471498643606278003300417280615959286105009015845041016544868919521694071291775367196000905858638928669323887595394619533047033452001301127757824 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogP6) / ((1 : Rat) - (q11EdgeS004G001082P04LogY ^ 2))))) = N3.frac (6741214361147320448920351273674713531729226573689549916737217626836675478544874936794086741286886131230594586016396966487582785571645960951950085158918570911302093) (28010157015881531441526977788417031270660653037144325150428471100340791369774534015852217447333516370460348755575987537689696724226928520223107879020500934186762240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G001082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (28010157015881531441526977788417031270660653037144325150428471100340791369774534015852217447333516370460348755575987537689696724226928520223107879020500934186762240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2671256734455254692223260668603613974634232810701782717745635137590483796098187829575750107510902058645281673009489778298349068091099597952185428525972455424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6741214361147320448920351273674713531729226573689549916737217626836675478544874936794086741286886131230594586016396966487582785571645960951950085158918570911302093 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 28010157015881531441526977788417031270660653037144325150428471100340791369774534015852217447333516370460348755575987537689696724226928520223107879020500934186762240) * (2671256734455254692223260668603613974634232810701782717745635137590483796098187829575750107510902058645281673009489778298349068091099597952185428525972455424000000000000000000000 : Int) = (2494466373800942918660416443603539756932023610766145533242306528300449121082210283602826239842059421958136782971616438543612197005440933836584958335650447733090108057596906255933 : Int) * 28010157015881531441526977788417031270660653037144325150428471100340791369774534015852217447333516370460348755575987537689696724226928520223107879020500934186762240 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogP6) / ((1 : Rat) - (q11EdgeS004G001082P04LogY ^ 2))))) + ((q11EdgeS004G001082P04LogK : Rat) * L2.lo)) = N3.frac (2494466373800942918660416443603539756932023610766145533242306528300449121082210283602826239842059421958136782971616438543612197005440933836584958335650447733090108057596906255933) (2671256734455254692223260668603613974634232810701782717745635137590483796098187829575750107510902058645281673009489778298349068091099597952185428525972455424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (337287560580212387005232958122360897227588945185636792215945755411522231691159603035493439884241150293667814283113827859229808340070582145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (72753654586705276471498643606278003300417280615959286105009015845041016544868919521694071291775367196000905858638928669323887595394619533047033452001301127757824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (28010157015881531441526977788417031270660653037144325150428471100340791369774534015852217447333516370460348755575987537689696724226928520223107879020500934186762240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((81175116082015104726347741590583424483959023120391344824304590902628346432787265069981638353846905869832623565380881023933346134722982424 : Int) * 72753654586705276471498643606278003300417280615959286105009015845041016544868919521694071291775367196000905858638928669323887595394619533047033452001301127757824 + (153851743648357064827112389841368683815850338306347552690757762384137999515880822034113610421997688440282502780000560462563317337231699308207069458867 : Int) * 337287560580212387005232958122360897227588945185636792215945755411522231691159603035493439884241150293667814283113827859229808340070582145) * (28010157015881531441526977788417031270660653037144325150428471100340791369774534015852217447333516370460348755575987537689696724226928520223107879020500934186762240 : Int) = (6741214361265786291529586213591590071907080460227754677233105242408558955580661196421314974253153611255532806115414493628183217127819715301618493626238014394629683 : Int) * 337287560580212387005232958122360897227588945185636792215945755411522231691159603035493439884241150293667814283113827859229808340070582145 * 72753654586705276471498643606278003300417280615959286105009015845041016544868919521694071291775367196000905858638928669323887595394619533047033452001301127757824 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogP6) / ((1 : Rat) - (q11EdgeS004G001082P04LogY ^ 2))))) = N3.frac (6741214361265786291529586213591590071907080460227754677233105242408558955580661196421314974253153611255532806115414493628183217127819715301618493626238014394629683) (28010157015881531441526977788417031270660653037144325150428471100340791369774534015852217447333516370460348755575987537689696724226928520223107879020500934186762240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (28010157015881531441526977788417031270660653037144325150428471100340791369774534015852217447333516370460348755575987537689696724226928520223107879020500934186762240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1398690524003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (28010157015881531441526977788417031270660653037144325150428471100340791369774534015852217447333516370460348755575987537689696724226928520223107879020500934186762240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6741214361265786291529586213591590071907080460227754677233105242408558955580661196421314974253153611255532806115414493628183217127819715301618493626238014394629683 : Int) * 1398690524003 + (1 : Int) * 28010157015881531441526977788417031270660653037144325150428471100340791369774534015852217447333516370460348755575987537689696724226928520223107879020500934186762240) * (28010157015881531441526977788417031270660653037144325150428471100340791369774534015852217447333516370460348755575987537689696724226928520223107879020500934186762240 : Int) = (6741214361285812277646742072354793868526301296445275938232576889195400314176996597985803966109052357926219351876589815009206930686307100595115674968650981464243763 : Int) * 28010157015881531441526977788417031270660653037144325150428471100340791369774534015852217447333516370460348755575987537689696724226928520223107879020500934186762240 * 1398690524003 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogP6) / ((1 : Rat) - (q11EdgeS004G001082P04LogY ^ 2))))) + ((q11EdgeS004G001082P04LogUp - q11EdgeS004G001082P04LogDown) / q11EdgeS004G001082P04LogDown)) = N3.frac (6741214361285812277646742072354793868526301296445275938232576889195400314176996597985803966109052357926219351876589815009206930686307100595115674968650981464243763) (28010157015881531441526977788417031270660653037144325150428471100340791369774534015852217447333516370460348755575987537689696724226928520223107879020500934186762240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G001082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (28010157015881531441526977788417031270660653037144325150428471100340791369774534015852217447333516370460348755575987537689696724226928520223107879020500934186762240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2671256734455254692223260668603613974634232810701782717745635137590483796098187829575750107510902058645281673009489778298349068091099597952185428525972455424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6741214361285812277646742072354793868526301296445275938232576889195400314176996597985803966109052357926219351876589815009206930686307100595115674968650981464243763 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 28010157015881531441526977788417031270660653037144325150428471100340791369774534015852217447333516370460348755575987537689696724226928520223107879020500934186762240) * (2671256734455254692223260668603613974634232810701782717745635137590483796098187829575750107510902058645281673009489778298349068091099597952185428525972455424000000000000000000000 : Int) = (2494466373814150528671936920487996569622625121819625972692190934904822019258646720474551133048840881834338124916075053359522964929772324902264058995398462094773455557350906055107 : Int) * 28010157015881531441526977788417031270660653037144325150428471100340791369774534015852217447333516370460348755575987537689696724226928520223107879020500934186762240 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogP6) / ((1 : Rat) - (q11EdgeS004G001082P04LogY ^ 2))))) + ((q11EdgeS004G001082P04LogUp - q11EdgeS004G001082P04LogDown) / q11EdgeS004G001082P04LogDown)) + ((q11EdgeS004G001082P04LogK : Rat) * L2.hi)) = N3.frac (2494466373814150528671936920487996569622625121819625972692190934904822019258646720474551133048840881834338124916075053359522964929772324902264058995398462094773455557350906055107) (2671256734455254692223260668603613974634232810701782717745635137590483796098187829575750107510902058645281673009489778298349068091099597952185428525972455424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2671256734455254692223260668603613974634232810701782717745635137590483796098187829575750107510902058645281673009489778298349068091099597952185428525972455424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1026743235763 : Int) * 2671256734455254692223260668603613974634232810701782717745635137590483796098187829575750107510902058645281673009489778298349068091099597952185428525972455424000000000000000000000 ≤ (2494466373800942918660416443603539756932023610766145533242306528300449121082210283602826239842059421958136782971616438543612197005440933836584958335650447733090108057596906255933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2077774868375517987879466188143059606139071277854428021135175910496661440918423939189430692874118394856391573286495323608739029149808878412441190505073760380107960322570487595008 rfl
  have hInt114 : (2494466373800942918660416443603539756932023610766145533242306528300449121082210283602826239842059421958136782971616438543612197005440933836584958335650447733090108057596906255933 : Int) * 1099511627776 < ((1026743235763 : Int)+1) * 2671256734455254692223260668603613974634232810701782717745635137590483796098187829575750107510902058645281673009489778298349068091099597952185428525972455424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 593481866079736704343794480460554368495161532847354696610459227093822355179763890386319414636783663788890099722994454689610038941290719539744238020898695043892039677429512404991 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogP6) / ((1 : Rat) - (q11EdgeS004G001082P04LogY ^ 2))))) + ((q11EdgeS004G001082P04LogK : Rat) * L2.lo))) = N3.frac (1026743235763) 1099511627776 := root129_rdn_cert (1026743235763 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2671256734455254692223260668603613974634232810701782717745635137590483796098187829575750107510902058645281673009489778298349068091099597952185428525972455424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1026743235770 : Int)-1) * 2671256734455254692223260668603613974634232810701782717745635137590483796098187829575750107510902058645281673009489778298349068091099597952185428525972455424000000000000000000000 < (2494466373814150528671936920487996569622625121819625972692190934904822019258646720474551133048840881834338124916075053359522964929772324902264058995398462094773455557350906055107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 572155244441463486524793371537377433311208983361941595275255198626087416156999600382977558188474967851978094537795678266421207682462583962623412147522040763288039079152327852031 rfl
  have hInt118 : (2494466373814150528671936920487996569622625121819625972692190934904822019258646720474551133048840881834338124916075053359522964929772324902264058995398462094773455557350906055107 : Int) * 1099511627776 ≤ (1026743235770 : Int) * 2671256734455254692223260668603613974634232810701782717745635137590483796098187829575750107510902058645281673009489778298349068091099597952185428525972455424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2099101490013791205698467297066236541323023827339841122470379938964396379941188229192772549322427090793303578471694100031927860408637013989562016378450414660711960920847672147968 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogP6) / ((1 : Rat) - (q11EdgeS004G001082P04LogY ^ 2))))) + ((q11EdgeS004G001082P04LogUp - q11EdgeS004G001082P04LogDown) / q11EdgeS004G001082P04LogDown)) + ((q11EdgeS004G001082P04LogK : Rat) * L2.hi))) = N3.frac (1026743235770) 1099511627776 := root129_rup_cert (1026743235770 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G001082P04LogPositive.lo = N3.frac (1026743235763) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G001082P04LogPositive.hi = N3.frac (513371617885) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1026743235763 : Int) * 1099511627776 = (1026743235763 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogP6) / ((1 : Rat) - (q11EdgeS004G001082P04LogY ^ 2))))) + ((q11EdgeS004G001082P04LogK : Rat) * L2.lo))) = q11EdgeS004G001082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1026743235770 : Int) * 549755813888 = (513371617885 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082P04LogY * q11EdgeS004G001082P04LogP6) / ((1 : Rat) - (q11EdgeS004G001082P04LogY ^ 2))))) + ((q11EdgeS004G001082P04LogUp - q11EdgeS004G001082P04LogDown) / q11EdgeS004G001082P04LogDown)) + ((q11EdgeS004G001082P04LogK : Rat) * L2.hi))) = q11EdgeS004G001082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G001082P04LogValue : QI := ⟨((1026743235763 : Rat) / 1099511627776), ((513371617885 : Rat) / 549755813888)⟩
theorem q11EdgeS004G001082P04LogValue_exact : logI q11EdgeS004G001082P04LogArgument = q11EdgeS004G001082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G001082P04LogArgument q11EdgeS004G001082P04LogK q11EdgeS004G001082P04LogPositive q11EdgeS004G001082P04LogValue q11EdgeS004G001082P04LogK_exact q11EdgeS004G001082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P04LogArgument = N3.frac (72515726545532862206543247206737859475022441) (28502332419199200701929519139095086025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28502332419199200701929519139095086025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28502332419199200701929519139095086024999999 rfl
  have hInt7 : (0 : Int) * 28502332419199200701929519139095086025000000 < (72515726545532862206543247206737859475022441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72515726545532862206543247206737859475022440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G001082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082P04LogPositive.lo = N3.frac (1026743235763) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G001082P04LogPositive.hi = N3.frac (513371617885) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G001082P04LogValue.lo = N3.frac (1026743235763) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G001082P04LogValue.hi = N3.frac (513371617885) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1026743235763 : Int) * 1099511627776 = (1026743235763 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G001082P04LogPositive.lo = q11EdgeS004G001082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (513371617885 : Int) * 549755813888 = (513371617885 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G001082P04LogPositive.hi = q11EdgeS004G001082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G001082P04AtanMagnitude : Rat := ((7977050433128166808979 : Rat) / 2980334365950000000000)
def q11EdgeS004G001082P04AtanReduced : Rat := ((2980334365950000000000 : Rat) / 7977050433128166808979)
def q11EdgeS004G001082P04AtanRatio : Rat := ((3944287030671833191021 : Rat) / 34888536098462667235916)
def q11EdgeS004G001082P04AtanDown : Rat := ((124304139367 : Rat) / 1099511627776)
def q11EdgeS004G001082P04AtanUp : Rat := ((15538017421 : Rat) / 137438953472)
def q11EdgeS004G001082P04AtanIndex : Nat := 1
theorem q11EdgeS004G001082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G001082P04AtanArgument = q11EdgeS004G001082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G001082P04AtanArgument = N3.frac (7977050433128166808979) (2980334365950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt5 : (0 : Int) * 2980334365950000000000 ≤ (7977050433128166808979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7977050433128166808979 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G001082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G001082P04AtanMagnitude = N3.frac (7977050433128166808979) (2980334365950000000000) := rfl
  have hInt8 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7977050433128166808979 : Int) * 2980334365950000000000 = (7977050433128166808979 : Int) * 2980334365950000000000 := rfl
  have hBridge11 : q11EdgeS004G001082P04AtanArgument = q11EdgeS004G001082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G001082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G001082P04AtanMagnitude = q11EdgeS004G001082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G001082P04AtanMagnitude = N3.frac (7977050433128166808979) (2980334365950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt5 : (1 : Int) * 2980334365950000000000 < (7977050433128166808979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4996716067178166808978 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G001082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7977050433128166808979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7977050433128166808979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2980334365950000000000 * (7977050433128166808979 : Int) = (2980334365950000000000 : Int) * 1 * (7977050433128166808979 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G001082P04AtanMagnitude) = N3.frac (2980334365950000000000) (7977050433128166808979) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G001082P04AtanReduced = N3.frac (2980334365950000000000) (7977050433128166808979) := rfl
  have hInt14 : (7977050433128166808979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7977050433128166808979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2980334365950000000000 : Int) * 7977050433128166808979 = (2980334365950000000000 : Int) * 7977050433128166808979 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G001082P04AtanMagnitude) = q11EdgeS004G001082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G001082P04AtanIndex_exact : atIdx q11EdgeS004G001082P04AtanReduced = q11EdgeS004G001082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G001082P04AtanReduced = N3.frac (2980334365950000000000) (7977050433128166808979) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7977050433128166808979 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7977050433128166808978 rfl
  have hInt12 : (1 : Int) * 7977050433128166808979 ≤ (2980334365950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15865624494471833191021 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G001082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (7977050433128166808979 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7977050433128166808978 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2980334365950000000000 : Int) * 8 < (3 : Int) * 7977050433128166808979 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88476371784500426936 rfl
  have hBridge25 : q11EdgeS004G001082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G001082P04AtanIndex]
theorem q11EdgeS004G001082P04AtanRatio_exact : (q11EdgeS004G001082P04AtanReduced - (q11EdgeS004G001082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G001082P04AtanReduced * ((q11EdgeS004G001082P04AtanIndex : Rat) / 4)) = q11EdgeS004G001082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G001082P04AtanReduced = N3.frac (2980334365950000000000) (7977050433128166808979) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G001082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G001082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G001082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G001082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7977050433128166808979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31908201732512667235916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2980334365950000000000 : Int) * 4 - (1 : Int) * 7977050433128166808979) * (31908201732512667235916 : Int) = (3944287030671833191021 : Int) * 7977050433128166808979 * 4 := rfl
  have hBridge16 : (q11EdgeS004G001082P04AtanReduced - ((q11EdgeS004G001082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3944287030671833191021) (31908201732512667235916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7977050433128166808979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7977050433128166808979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2980334365950000000000 : Int) * (1 : Int) * (7977050433128166808979 : Int) = (745083591487500000000 : Int) * 7977050433128166808979 * 4 := rfl
  have hBridge22 : (q11EdgeS004G001082P04AtanReduced * ((q11EdgeS004G001082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (745083591487500000000) (7977050433128166808979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7977050433128166808979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7977050433128166808979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7977050433128166808979 + (745083591487500000000 : Int) * 1) * (7977050433128166808979 : Int) = (8722134024615666808979 : Int) * 1 * 7977050433128166808979 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G001082P04AtanReduced * ((q11EdgeS004G001082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8722134024615666808979) (7977050433128166808979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31908201732512667235916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7977050433128166808979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34888536098462667235916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8722134024615666808979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3944287030671833191021 : Int) * 7977050433128166808979 * (34888536098462667235916 : Int) = (3944287030671833191021 : Int) * 31908201732512667235916 * (8722134024615666808979 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082P04AtanReduced - ((q11EdgeS004G001082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082P04AtanReduced * ((q11EdgeS004G001082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3944287030671833191021) (34888536098462667235916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G001082P04AtanRatio = N3.frac (3944287030671833191021) (34888536098462667235916) := rfl
  have hInt35 : (34888536098462667235916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34888536098462667235916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3944287030671833191021 : Int) * 34888536098462667235916 = (3944287030671833191021 : Int) * 34888536098462667235916 := rfl
  have hBridge38 : ((q11EdgeS004G001082P04AtanReduced - ((q11EdgeS004G001082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082P04AtanReduced * ((q11EdgeS004G001082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G001082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G001082P04AtanDown_exact : rdn q11EdgeS004G001082P04AtanRatio = q11EdgeS004G001082P04AtanDown := by
  have hBridge1 : q11EdgeS004G001082P04AtanRatio = N3.frac (3944287030671833191021) (34888536098462667235916) := rfl
  have hInt2 : 0 < (34888536098462667235916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (124304139367 : Int) * 34888536098462667235916 ≤ (3944287030671833191021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15839128193596925494124 rfl
  have hInt4 : (3944287030671833191021 : Int) * 1099511627776 < ((124304139367 : Int)+1) * 34888536098462667235916 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19049407904865741741791 rfl
  have hBridge5 : (rdn q11EdgeS004G001082P04AtanRatio) = N3.frac (124304139367) 1099511627776 := root129_rdn_cert (124304139367 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082P04AtanDown = N3.frac (124304139367) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124304139367 : Int) * 1099511627776 = (124304139367 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G001082P04AtanRatio) = q11EdgeS004G001082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G001082P04AtanUp_exact : rup q11EdgeS004G001082P04AtanRatio = q11EdgeS004G001082P04AtanUp := by
  have hBridge1 : q11EdgeS004G001082P04AtanRatio = N3.frac (3944287030671833191021) (34888536098462667235916) := rfl
  have hInt2 : 0 < (34888536098462667235916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((124304139368 : Int)-1) * 34888536098462667235916 < (3944287030671833191021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15839128193596925494123 rfl
  have hInt4 : (3944287030671833191021 : Int) * 1099511627776 ≤ (124304139368 : Int) * 34888536098462667235916 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19049407904865741741792 rfl
  have hBridge5 : (rup q11EdgeS004G001082P04AtanRatio) = N3.frac (124304139368) 1099511627776 := root129_rup_cert (124304139368 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082P04AtanUp = N3.frac (15538017421) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124304139368 : Int) * 137438953472 = (15538017421 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G001082P04AtanRatio) = q11EdgeS004G001082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G001082P04AtanH0 : Rat := ((8909665613511954779408619773324357307959334165319440759807454916262600815638796155329299589736598816489967614780453149735093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G001082P04AtanH1 : Rat := ((2448316822640735255014023693690561129572833406336627309256123053920332857320672412441176228164032123 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G001082P04AtanH2 : Rat := ((1213356678430091973959524499449289929723535512706492831786968925222777257813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G001082P04AtanH3 : Rat := ((143265363303734795401132474982934211714353724826719 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G001082P04AtanH4 : Rat := ((13159120344186985889321735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G001082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082P04AtanP1 : Rat := ((15451519063770559160689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G001082P04AtanP2 : Rat := ((238749441378065017090704488848935736122954721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G001082P04AtanP3 : Rat := ((3689041544917743170793690596653287145476933263955148791720510162769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G001082P04AtanP4 : Rat := ((57001295758338104127055443165542958134083597129933410670753824097598705148737175416187841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G001082P04AtanP5 : Rat := ((880756608069585127736206619419931411656813334193551905028363827829110388345411517379745484797263250024926982449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G001082P04AtanP6 : Rat := ((13609027520129089304402676655810704436624660043728478025930256262015562141761385691137864314689540415243311073757182019211410873747361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G001082P04AtanH6_exact : hsum (-q11EdgeS004G001082P04AtanDown ^ 2) 6 0 = q11EdgeS004G001082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G001082P04AtanDown = N3.frac (124304139367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124304139367 : Int) * (124304139367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15451519063770559160689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P04AtanDown ^ 2) = (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) := pow_two q11EdgeS004G001082P04AtanDown
  have hBridge8 : (q11EdgeS004G001082P04AtanDown ^ 2) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P04AtanDown ^ 2)) = N3.frac (-15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G001082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G001082P04AtanH5_exact : hsum (-q11EdgeS004G001082P04AtanDown ^ 2) 5 1 = q11EdgeS004G001082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G001082P04AtanDown = N3.frac (124304139367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124304139367 : Int) * (124304139367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15451519063770559160689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P04AtanDown ^ 2) = (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) := pow_two q11EdgeS004G001082P04AtanDown
  have hBridge8 : (q11EdgeS004G001082P04AtanDown ^ 2) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P04AtanDown ^ 2)) = N3.frac (-15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15451519063770559160689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P04AtanDown ^ 2)) * q11EdgeS004G001082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082P04AtanDown ^ 2)) * q11EdgeS004G001082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082P04AtanDown ^ 2)) * q11EdgeS004G001082P04AtanH6)) = q11EdgeS004G001082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P04AtanDown ^ 2) 5 0 q11EdgeS004G001082P04AtanH6 q11EdgeS004G001082P04AtanH5 q11EdgeS004G001082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f884121052a92f14 : q11EdgeS004G001082P04AtanH4 = N3.frac (13159120344186985889321735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G001082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P04AtanH4_exact : hsum (-q11EdgeS004G001082P04AtanDown ^ 2) 4 2 = q11EdgeS004G001082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G001082P04AtanDown = N3.frac (124304139367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124304139367 : Int) * (124304139367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15451519063770559160689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P04AtanDown ^ 2) = (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) := pow_two q11EdgeS004G001082P04AtanDown
  have hBridge8 : (q11EdgeS004G001082P04AtanDown ^ 2) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P04AtanDown ^ 2)) = N3.frac (-15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P04AtanH4 = N3.frac (13159120344186985889321735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f884121052a92f14
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15451519063770559160689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15451519063770559160689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P04AtanDown ^ 2)) * q11EdgeS004G001082P04AtanH5) = N3.frac (-15451519063770559160689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15451519063770559160689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13159120344186985889321735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082P04AtanDown ^ 2)) * q11EdgeS004G001082P04AtanH5)) = N3.frac (13159120344186985889321735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13159120344186985889321735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13159120344186985889321735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082P04AtanDown ^ 2)) * q11EdgeS004G001082P04AtanH5)) = q11EdgeS004G001082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P04AtanDown ^ 2) 4 1 q11EdgeS004G001082P04AtanH5 q11EdgeS004G001082P04AtanH4 q11EdgeS004G001082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c5f1ccb131259e1a : q11EdgeS004G001082P04AtanH3 = N3.frac (143265363303734795401132474982934211714353724826719) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G001082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P04AtanH3_exact : hsum (-q11EdgeS004G001082P04AtanDown ^ 2) 3 3 = q11EdgeS004G001082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G001082P04AtanDown = N3.frac (124304139367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124304139367 : Int) * (124304139367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15451519063770559160689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P04AtanDown ^ 2) = (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) := pow_two q11EdgeS004G001082P04AtanDown
  have hBridge8 : (q11EdgeS004G001082P04AtanDown ^ 2) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P04AtanDown ^ 2)) = N3.frac (-15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P04AtanH3 = N3.frac (143265363303734795401132474982934211714353724826719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c5f1ccb131259e1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P04AtanH4 = N3.frac (13159120344186985889321735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f884121052a92f14
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15451519063770559160689 : Int) * (13159120344186985889321735 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-203328398860656214433189065139686747369085275415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P04AtanDown ^ 2)) * q11EdgeS004G001082P04AtanH4) = N3.frac (-203328398860656214433189065139686747369085275415) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-203328398860656214433189065139686747369085275415 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143265363303734795401132474982934211714353724826719 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082P04AtanDown ^ 2)) * q11EdgeS004G001082P04AtanH4)) = N3.frac (143265363303734795401132474982934211714353724826719) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143265363303734795401132474982934211714353724826719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143265363303734795401132474982934211714353724826719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082P04AtanDown ^ 2)) * q11EdgeS004G001082P04AtanH4)) = q11EdgeS004G001082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P04AtanDown ^ 2) 3 2 q11EdgeS004G001082P04AtanH4 q11EdgeS004G001082P04AtanH3 q11EdgeS004G001082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dd91b93f225d0e26 : q11EdgeS004G001082P04AtanH2 = N3.frac (1213356678430091973959524499449289929723535512706492831786968925222777257813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G001082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P04AtanH2_exact : hsum (-q11EdgeS004G001082P04AtanDown ^ 2) 2 4 = q11EdgeS004G001082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G001082P04AtanDown = N3.frac (124304139367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124304139367 : Int) * (124304139367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15451519063770559160689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P04AtanDown ^ 2) = (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) := pow_two q11EdgeS004G001082P04AtanDown
  have hBridge8 : (q11EdgeS004G001082P04AtanDown ^ 2) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P04AtanDown ^ 2)) = N3.frac (-15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P04AtanH2 = N3.frac (1213356678430091973959524499449289929723535512706492831786968925222777257813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dd91b93f225d0e26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P04AtanH3 = N3.frac (143265363303734795401132474982934211714353724826719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c5f1ccb131259e1a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15451519063770559160689 : Int) * (143265363303734795401132474982934211714353724826719 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2213667492265673288340133713110520348982165565662221238260834454601649391 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P04AtanDown ^ 2)) * q11EdgeS004G001082P04AtanH3) = N3.frac (-2213667492265673288340133713110520348982165565662221238260834454601649391) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2213667492265673288340133713110520348982165565662221238260834454601649391 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213356678430091973959524499449289929723535512706492831786968925222777257813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082P04AtanDown ^ 2)) * q11EdgeS004G001082P04AtanH3)) = N3.frac (1213356678430091973959524499449289929723535512706492831786968925222777257813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213356678430091973959524499449289929723535512706492831786968925222777257813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213356678430091973959524499449289929723535512706492831786968925222777257813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082P04AtanDown ^ 2)) * q11EdgeS004G001082P04AtanH3)) = q11EdgeS004G001082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P04AtanDown ^ 2) 2 3 q11EdgeS004G001082P04AtanH3 q11EdgeS004G001082P04AtanH2 q11EdgeS004G001082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fc709d8095264468 : q11EdgeS004G001082P04AtanH1 = N3.frac (2448316822640735255014023693690561129572833406336627309256123053920332857320672412441176228164032123) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G001082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P04AtanH1_exact : hsum (-q11EdgeS004G001082P04AtanDown ^ 2) 1 5 = q11EdgeS004G001082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G001082P04AtanDown = N3.frac (124304139367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124304139367 : Int) * (124304139367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15451519063770559160689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P04AtanDown ^ 2) = (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) := pow_two q11EdgeS004G001082P04AtanDown
  have hBridge8 : (q11EdgeS004G001082P04AtanDown ^ 2) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P04AtanDown ^ 2)) = N3.frac (-15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P04AtanH1 = N3.frac (2448316822640735255014023693690561129572833406336627309256123053920332857320672412441176228164032123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc709d8095264468
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P04AtanH2 = N3.frac (1213356678430091973959524499449289929723535512706492831786968925222777257813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dd91b93f225d0e26
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15451519063770559160689 : Int) * (1213356678430091973959524499449289929723535512706492831786968925222777257813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-18748203847915890152226376935271562793290316985306640032710003114330925955967422835344982247713157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P04AtanDown ^ 2)) * q11EdgeS004G001082P04AtanH2) = N3.frac (-18748203847915890152226376935271562793290316985306640032710003114330925955967422835344982247713157) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-18748203847915890152226376935271562793290316985306640032710003114330925955967422835344982247713157 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2448316822640735255014023693690561129572833406336627309256123053920332857320672412441176228164032123 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082P04AtanDown ^ 2)) * q11EdgeS004G001082P04AtanH2)) = N3.frac (2448316822640735255014023693690561129572833406336627309256123053920332857320672412441176228164032123) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2448316822640735255014023693690561129572833406336627309256123053920332857320672412441176228164032123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2448316822640735255014023693690561129572833406336627309256123053920332857320672412441176228164032123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082P04AtanDown ^ 2)) * q11EdgeS004G001082P04AtanH2)) = q11EdgeS004G001082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P04AtanDown ^ 2) 1 4 q11EdgeS004G001082P04AtanH2 q11EdgeS004G001082P04AtanH1 q11EdgeS004G001082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_71d9b263887a6f65 : q11EdgeS004G001082P04AtanH0 = N3.frac (8909665613511954779408619773324357307959334165319440759807454916262600815638796155329299589736598816489967614780453149735093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G001082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P04AtanH0_exact : hsum (-q11EdgeS004G001082P04AtanDown ^ 2) 0 6 = q11EdgeS004G001082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G001082P04AtanDown = N3.frac (124304139367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124304139367 : Int) * (124304139367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15451519063770559160689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P04AtanDown ^ 2) = (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) := pow_two q11EdgeS004G001082P04AtanDown
  have hBridge8 : (q11EdgeS004G001082P04AtanDown ^ 2) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P04AtanDown ^ 2)) = N3.frac (-15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P04AtanH0 = N3.frac (8909665613511954779408619773324357307959334165319440759807454916262600815638796155329299589736598816489967614780453149735093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_71d9b263887a6f65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P04AtanH1 = N3.frac (2448316822640735255014023693690561129572833406336627309256123053920332857320672412441176228164032123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc709d8095264468
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15451519063770559160689 : Int) * (2448316822640735255014023693690561129572833406336627309256123053920332857320672412441176228164032123 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-37830214059183483749140157666078836593096406833818712150779754150743194649558584062421559379078769435436876105116914812747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P04AtanDown ^ 2)) * q11EdgeS004G001082P04AtanH1) = N3.frac (-37830214059183483749140157666078836593096406833818712150779754150743194649558584062421559379078769435436876105116914812747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-37830214059183483749140157666078836593096406833818712150779754150743194649558584062421559379078769435436876105116914812747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8909665613511954779408619773324357307959334165319440759807454916262600815638796155329299589736598816489967614780453149735093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082P04AtanDown ^ 2)) * q11EdgeS004G001082P04AtanH1)) = N3.frac (8909665613511954779408619773324357307959334165319440759807454916262600815638796155329299589736598816489967614780453149735093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8909665613511954779408619773324357307959334165319440759807454916262600815638796155329299589736598816489967614780453149735093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8909665613511954779408619773324357307959334165319440759807454916262600815638796155329299589736598816489967614780453149735093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082P04AtanDown ^ 2)) * q11EdgeS004G001082P04AtanH1)) = q11EdgeS004G001082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P04AtanDown ^ 2) 0 5 q11EdgeS004G001082P04AtanH1 q11EdgeS004G001082P04AtanH0 q11EdgeS004G001082P04AtanH1_exact hBridge33
theorem q11EdgeS004G001082P04AtanP0_exact : (q11EdgeS004G001082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G001082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G001082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1b6f5e70a57f3ef7 : q11EdgeS004G001082P04AtanP1 = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G001082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P04AtanP1_exact : (q11EdgeS004G001082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G001082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G001082P04AtanP1 = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b6f5e70a57f3ef7
  have hBridge2 : q11EdgeS004G001082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082P04AtanDown = N3.frac (124304139367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124304139367 : Int) * (124304139367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15451519063770559160689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P04AtanDown ^ 2) = (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) := pow_two q11EdgeS004G001082P04AtanDown
  have hBridge10 : (q11EdgeS004G001082P04AtanDown ^ 2) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15451519063770559160689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15451519063770559160689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P04AtanP0 * (q11EdgeS004G001082P04AtanDown ^ 2)) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15451519063770559160689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15451519063770559160689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P04AtanP0 * (q11EdgeS004G001082P04AtanDown ^ 2)) = q11EdgeS004G001082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P04AtanDown ^ 2) 0 q11EdgeS004G001082P04AtanP0 q11EdgeS004G001082P04AtanP1 q11EdgeS004G001082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a7fe5a99561c4286 : q11EdgeS004G001082P04AtanP2 = N3.frac (238749441378065017090704488848935736122954721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G001082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P04AtanP2_exact : (q11EdgeS004G001082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G001082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G001082P04AtanP2 = N3.frac (238749441378065017090704488848935736122954721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a7fe5a99561c4286
  have hBridge2 : q11EdgeS004G001082P04AtanP1 = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b6f5e70a57f3ef7
  have hBridge3 : q11EdgeS004G001082P04AtanDown = N3.frac (124304139367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124304139367 : Int) * (124304139367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15451519063770559160689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P04AtanDown ^ 2) = (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) := pow_two q11EdgeS004G001082P04AtanDown
  have hBridge10 : (q11EdgeS004G001082P04AtanDown ^ 2) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15451519063770559160689 : Int) * (15451519063770559160689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (238749441378065017090704488848935736122954721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P04AtanP1 * (q11EdgeS004G001082P04AtanDown ^ 2)) = N3.frac (238749441378065017090704488848935736122954721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238749441378065017090704488848935736122954721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (238749441378065017090704488848935736122954721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P04AtanP1 * (q11EdgeS004G001082P04AtanDown ^ 2)) = q11EdgeS004G001082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P04AtanDown ^ 2) 1 q11EdgeS004G001082P04AtanP1 q11EdgeS004G001082P04AtanP2 q11EdgeS004G001082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_46bae2afb3de6eac : q11EdgeS004G001082P04AtanP3 = N3.frac (3689041544917743170793690596653287145476933263955148791720510162769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G001082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P04AtanP3_exact : (q11EdgeS004G001082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G001082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G001082P04AtanP3 = N3.frac (3689041544917743170793690596653287145476933263955148791720510162769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_46bae2afb3de6eac
  have hBridge2 : q11EdgeS004G001082P04AtanP2 = N3.frac (238749441378065017090704488848935736122954721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a7fe5a99561c4286
  have hBridge3 : q11EdgeS004G001082P04AtanDown = N3.frac (124304139367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124304139367 : Int) * (124304139367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15451519063770559160689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P04AtanDown ^ 2) = (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) := pow_two q11EdgeS004G001082P04AtanDown
  have hBridge10 : (q11EdgeS004G001082P04AtanDown ^ 2) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (238749441378065017090704488848935736122954721 : Int) * (15451519063770559160689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3689041544917743170793690596653287145476933263955148791720510162769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P04AtanP2 * (q11EdgeS004G001082P04AtanDown ^ 2)) = N3.frac (3689041544917743170793690596653287145476933263955148791720510162769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3689041544917743170793690596653287145476933263955148791720510162769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3689041544917743170793690596653287145476933263955148791720510162769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P04AtanP2 * (q11EdgeS004G001082P04AtanDown ^ 2)) = q11EdgeS004G001082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P04AtanDown ^ 2) 2 q11EdgeS004G001082P04AtanP2 q11EdgeS004G001082P04AtanP3 q11EdgeS004G001082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2f18f3fe36f0cbd5 : q11EdgeS004G001082P04AtanP4 = N3.frac (57001295758338104127055443165542958134083597129933410670753824097598705148737175416187841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G001082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P04AtanP4_exact : (q11EdgeS004G001082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G001082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G001082P04AtanP4 = N3.frac (57001295758338104127055443165542958134083597129933410670753824097598705148737175416187841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f18f3fe36f0cbd5
  have hBridge2 : q11EdgeS004G001082P04AtanP3 = N3.frac (3689041544917743170793690596653287145476933263955148791720510162769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_46bae2afb3de6eac
  have hBridge3 : q11EdgeS004G001082P04AtanDown = N3.frac (124304139367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124304139367 : Int) * (124304139367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15451519063770559160689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P04AtanDown ^ 2) = (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) := pow_two q11EdgeS004G001082P04AtanDown
  have hBridge10 : (q11EdgeS004G001082P04AtanDown ^ 2) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3689041544917743170793690596653287145476933263955148791720510162769 : Int) * (15451519063770559160689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (57001295758338104127055443165542958134083597129933410670753824097598705148737175416187841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P04AtanP3 * (q11EdgeS004G001082P04AtanDown ^ 2)) = N3.frac (57001295758338104127055443165542958134083597129933410670753824097598705148737175416187841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57001295758338104127055443165542958134083597129933410670753824097598705148737175416187841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (57001295758338104127055443165542958134083597129933410670753824097598705148737175416187841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P04AtanP3 * (q11EdgeS004G001082P04AtanDown ^ 2)) = q11EdgeS004G001082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P04AtanDown ^ 2) 3 q11EdgeS004G001082P04AtanP3 q11EdgeS004G001082P04AtanP4 q11EdgeS004G001082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_de2d2404136f0e3e : q11EdgeS004G001082P04AtanP5 = N3.frac (880756608069585127736206619419931411656813334193551905028363827829110388345411517379745484797263250024926982449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G001082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P04AtanP5_exact : (q11EdgeS004G001082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G001082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G001082P04AtanP5 = N3.frac (880756608069585127736206619419931411656813334193551905028363827829110388345411517379745484797263250024926982449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_de2d2404136f0e3e
  have hBridge2 : q11EdgeS004G001082P04AtanP4 = N3.frac (57001295758338104127055443165542958134083597129933410670753824097598705148737175416187841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f18f3fe36f0cbd5
  have hBridge3 : q11EdgeS004G001082P04AtanDown = N3.frac (124304139367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124304139367 : Int) * (124304139367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15451519063770559160689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P04AtanDown ^ 2) = (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) := pow_two q11EdgeS004G001082P04AtanDown
  have hBridge10 : (q11EdgeS004G001082P04AtanDown ^ 2) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57001295758338104127055443165542958134083597129933410670753824097598705148737175416187841 : Int) * (15451519063770559160689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (880756608069585127736206619419931411656813334193551905028363827829110388345411517379745484797263250024926982449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P04AtanP4 * (q11EdgeS004G001082P04AtanDown ^ 2)) = N3.frac (880756608069585127736206619419931411656813334193551905028363827829110388345411517379745484797263250024926982449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (880756608069585127736206619419931411656813334193551905028363827829110388345411517379745484797263250024926982449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (880756608069585127736206619419931411656813334193551905028363827829110388345411517379745484797263250024926982449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P04AtanP4 * (q11EdgeS004G001082P04AtanDown ^ 2)) = q11EdgeS004G001082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P04AtanDown ^ 2) 4 q11EdgeS004G001082P04AtanP4 q11EdgeS004G001082P04AtanP5 q11EdgeS004G001082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_259137de6694871c : q11EdgeS004G001082P04AtanP6 = N3.frac (13609027520129089304402676655810704436624660043728478025930256262015562141761385691137864314689540415243311073757182019211410873747361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G001082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P04AtanP6_exact : (q11EdgeS004G001082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G001082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G001082P04AtanP6 = N3.frac (13609027520129089304402676655810704436624660043728478025930256262015562141761385691137864314689540415243311073757182019211410873747361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_259137de6694871c
  have hBridge2 : q11EdgeS004G001082P04AtanP5 = N3.frac (880756608069585127736206619419931411656813334193551905028363827829110388345411517379745484797263250024926982449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_de2d2404136f0e3e
  have hBridge3 : q11EdgeS004G001082P04AtanDown = N3.frac (124304139367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124304139367 : Int) * (124304139367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15451519063770559160689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P04AtanDown ^ 2) = (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanDown) := pow_two q11EdgeS004G001082P04AtanDown
  have hBridge10 : (q11EdgeS004G001082P04AtanDown ^ 2) = N3.frac (15451519063770559160689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (880756608069585127736206619419931411656813334193551905028363827829110388345411517379745484797263250024926982449 : Int) * (15451519063770559160689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13609027520129089304402676655810704436624660043728478025930256262015562141761385691137864314689540415243311073757182019211410873747361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P04AtanP5 * (q11EdgeS004G001082P04AtanDown ^ 2)) = N3.frac (13609027520129089304402676655810704436624660043728478025930256262015562141761385691137864314689540415243311073757182019211410873747361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13609027520129089304402676655810704436624660043728478025930256262015562141761385691137864314689540415243311073757182019211410873747361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13609027520129089304402676655810704436624660043728478025930256262015562141761385691137864314689540415243311073757182019211410873747361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P04AtanP5 * (q11EdgeS004G001082P04AtanDown ^ 2)) = q11EdgeS004G001082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P04AtanDown ^ 2) 5 q11EdgeS004G001082P04AtanP5 q11EdgeS004G001082P04AtanP6 q11EdgeS004G001082P04AtanP5_exact hBridge19
def q11EdgeS004G001082P04AtanSeries : QI := ⟨((17405640184575553480115775741610674211264367338466294568974224315274544580388066650911277096699423143455640792271938911194194824707142131080009523708277208358273 : Rat) / (45045 * 2 ^ 520)), ((17405640184727895836647594062146304306161982812580738386451300164619610584720905676736624468201567299937042246832230449591681636923797950047083913558715800511103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G001082P04AtanShifted : QI := ⟨((5272138646876324579223190412760370742677922371932199823753120391648591149145116611426307551954205288041436096309682629407258820971458061544431764297845382291598581476606409649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((5272138646890853078525200293888320782494681023246846084486627315556826813178912219216716655748140260170233832818422745414724100032135120166539894733778097552425397759295816783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G001082P04AtanPositive : QI := ⟨((17889234331569643851447768333977077674434751790685080473401155011115790341005789433391889291951747091316442993179430348995505115427596975240563877244836846591059521972850195377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((17889234331584172350823503155071368569518882506946526336040461255506030931760722471020243569175206346107599180342580641382401239831537005561977103341324265616929930018171323471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G001082P04AtanValue : QI := ⟨((1333973358849 : Rat) / 1099511627776), ((1333973358851 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bc4a95560d7834ec : q11EdgeS004G001082P04AtanSeries.lo = N3.frac (17405640184575553480115775741610674211264367338466294568974224315274544580388066650911277096699423143455640792271938911194194824707142131080009523708277208358273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0b8926b36c9ef9f : q11EdgeS004G001082P04AtanSeries.hi = N3.frac (17405640184727895836647594062146304306161982812580738386451300164619610584720905676736624468201567299937042246832230449591681636923797950047083913558715800511103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P04AtanSeries_exact : atser q11EdgeS004G001082P04AtanRatio = q11EdgeS004G001082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G001082P04AtanRatio q11EdgeS004G001082P04AtanDown q11EdgeS004G001082P04AtanUp q11EdgeS004G001082P04AtanH0 q11EdgeS004G001082P04AtanP6 q11EdgeS004G001082P04AtanSeries
    q11EdgeS004G001082P04AtanDown_exact q11EdgeS004G001082P04AtanUp_exact q11EdgeS004G001082P04AtanH0_exact q11EdgeS004G001082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P04AtanDown = N3.frac (124304139367) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G001082P04AtanUp = N3.frac (15538017421) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G001082P04AtanH0 = N3.frac (8909665613511954779408619773324357307959334165319440759807454916262600815638796155329299589736598816489967614780453149735093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_71d9b263887a6f65
  have hBridge7 : q11EdgeS004G001082P04AtanP6 = N3.frac (13609027520129089304402676655810704436624660043728478025930256262015562141761385691137864314689540415243311073757182019211410873747361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_259137de6694871c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (124304139367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124304139367 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G001082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (124304139367 : Int) * (8909665613511954779408619773324357307959334165319440759807454916262600815638796155329299589736598816489967614780453149735093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1107508316135357585220210814144422859704282012454392382281606247996675646557052790424157035981114102105536192144986017432085119402706131 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanH0) = N3.frac (1107508316135357585220210814144422859704282012454392382281606247996675646557052790424157035981114102105536192144986017432085119402706131) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (124304139367 : Int) * (13609027520129089304402676655810704436624660043728478025930256262015562141761385691137864314689540415243311073757182019211410873747361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1691658453511464714725259405711731294660636961144621046842031614215606904792356297810240702583904577113583590926847170033241688686991203292460487 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanP6) = N3.frac (1691658453511464714725259405711731294660636961144621046842031614215606904792356297810240702583904577113583590926847170033241688686991203292460487) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691658453511464714725259405711731294660636961144621046842031614215606904792356297810240702583904577113583590926847170033241688686991203292460487 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1691658453511464714725259405711731294660636961144621046842031614215606904792356297810240702583904577113583590926847170033241688686991203292460487 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanP6) / (13 : Rat)) = N3.frac (1691658453511464714725259405711731294660636961144621046842031614215606904792356297810240702583904577113583590926847170033241688686991203292460487) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1107508316135357585220210814144422859704282012454392382281606247996675646557052790424157035981114102105536192144986017432085119402706131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1691658453511464714725259405711731294660636961144621046842031614215606904792356297810240702583904577113583590926847170033241688686991203292460487 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17405640184575553480115775741610674211264367338466294568974224315274544580388066650911277096699423143455640792271938911194194824707142131080009523708277208358273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanH0) - ((q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanP6) / (13 : Rat))) = N3.frac (17405640184575553480115775741610674211264367338466294568974224315274544580388066650911277096699423143455640792271938911194194824707142131080009523708277208358273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1107508316135357585220210814144422859704282012454392382281606247996675646557052790424157035981114102105536192144986017432085119402706131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1691658453511464714725259405711731294660636961144621046842031614215606904792356297810240702583904577113583590926847170033241688686991203292460487 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17405640184587276673198610192083720258945949636338292783114956539129159859474580806761488125843248111524547250991336045479317875595472495982610372747093959533183 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanH0) + ((q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanP6) / (13 : Rat))) = N3.frac (17405640184587276673198610192083720258945949636338292783114956539129159859474580806761488125843248111524547250991336045479317875595472495982610372747093959533183) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15538017421 : Int) * 1099511627776 - (124304139367 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G001082P04AtanUp - q11EdgeS004G001082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17405640184587276673198610192083720258945949636338292783114956539129159859474580806761488125843248111524547250991336045479317875595472495982610372747093959533183 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17405640184727895836647594062146304306161982812580738386451300164619610584720905676736624468201567299937042246832230449591681636923797950047083913558715800511103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanH0) + ((q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G001082P04AtanUp - q11EdgeS004G001082P04AtanDown)) = N3.frac (17405640184727895836647594062146304306161982812580738386451300164619610584720905676736624468201567299937042246832230449591681636923797950047083913558715800511103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G001082P04AtanSeries.lo = N3.frac (17405640184575553480115775741610674211264367338466294568974224315274544580388066650911277096699423143455640792271938911194194824707142131080009523708277208358273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc4a95560d7834ec
  have hBridge52 : q11EdgeS004G001082P04AtanSeries.hi = N3.frac (17405640184727895836647594062146304306161982812580738386451300164619610584720905676736624468201567299937042246832230449591681636923797950047083913558715800511103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0b8926b36c9ef9f
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17405640184575553480115775741610674211264367338466294568974224315274544580388066650911277096699423143455640792271938911194194824707142131080009523708277208358273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17405640184575553480115775741610674211264367338466294568974224315274544580388066650911277096699423143455640792271938911194194824707142131080009523708277208358273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanH0) - ((q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanP6) / (13 : Rat))) = q11EdgeS004G001082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17405640184727895836647594062146304306161982812580738386451300164619610584720905676736624468201567299937042246832230449591681636923797950047083913558715800511103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17405640184727895836647594062146304306161982812580738386451300164619610584720905676736624468201567299937042246832230449591681636923797950047083913558715800511103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanH0) + ((q11EdgeS004G001082P04AtanDown * q11EdgeS004G001082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G001082P04AtanUp - q11EdgeS004G001082P04AtanDown)) = q11EdgeS004G001082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e921078aac9ec059 : q11EdgeS004G001082P04AtanShifted.lo = N3.frac (5272138646876324579223190412760370742677922371932199823753120391648591149145116611426307551954205288041436096309682629407258820971458061544431764297845382291598581476606409649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8ecb6bdf2eb2665 : q11EdgeS004G001082P04AtanShifted.hi = N3.frac (5272138646890853078525200293888320782494681023246846084486627315556826813178912219216716655748140260170233832818422745414724100032135120166539894733778097552425397759295816783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P04AtanShifted_exact : atanS q11EdgeS004G001082P04AtanReduced = q11EdgeS004G001082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G001082P04AtanReduced q11EdgeS004G001082P04AtanRatio q11EdgeS004G001082P04AtanIndex q11EdgeS004G001082P04AtanSeries q11EdgeS004G001082P04AtanShifted
    q11EdgeS004G001082P04AtanIndex_exact q11EdgeS004G001082P04AtanRatio_exact q11EdgeS004G001082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G001082P04AtanSeries.lo = N3.frac (17405640184575553480115775741610674211264367338466294568974224315274544580388066650911277096699423143455640792271938911194194824707142131080009523708277208358273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc4a95560d7834ec
  have hBridge9 : q11EdgeS004G001082P04AtanSeries.hi = N3.frac (17405640184727895836647594062146304306161982812580738386451300164619610584720905676736624468201567299937042246832230449591681636923797950047083913558715800511103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0b8926b36c9ef9f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17405640184575553480115775741610674211264367338466294568974224315274544580388066650911277096699423143455640792271938911194194824707142131080009523708277208358273 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5272138646876324579223190412760370742677922371932199823753120391648591149145116611426307551954205288041436096309682629407258820971458061544431764297845382291598581476606409649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G001082P04AtanSeries.lo) = N3.frac (5272138646876324579223190412760370742677922371932199823753120391648591149145116611426307551954205288041436096309682629407258820971458061544431764297845382291598581476606409649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17405640184727895836647594062146304306161982812580738386451300164619610584720905676736624468201567299937042246832230449591681636923797950047083913558715800511103 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5272138646890853078525200293888320782494681023246846084486627315556826813178912219216716655748140260170233832818422745414724100032135120166539894733778097552425397759295816783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G001082P04AtanSeries.hi) = N3.frac (5272138646890853078525200293888320782494681023246846084486627315556826813178912219216716655748140260170233832818422745414724100032135120166539894733778097552425397759295816783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G001082P04AtanShifted.lo = N3.frac (5272138646876324579223190412760370742677922371932199823753120391648591149145116611426307551954205288041436096309682629407258820971458061544431764297845382291598581476606409649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e921078aac9ec059
  have hBridge21 : q11EdgeS004G001082P04AtanShifted.hi = N3.frac (5272138646890853078525200293888320782494681023246846084486627315556826813178912219216716655748140260170233832818422745414724100032135120166539894733778097552425397759295816783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8ecb6bdf2eb2665
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5272138646876324579223190412760370742677922371932199823753120391648591149145116611426307551954205288041436096309682629407258820971458061544431764297845382291598581476606409649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5272138646876324579223190412760370742677922371932199823753120391648591149145116611426307551954205288041436096309682629407258820971458061544431764297845382291598581476606409649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G001082P04AtanSeries.lo) = q11EdgeS004G001082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (5272138646890853078525200293888320782494681023246846084486627315556826813178912219216716655748140260170233832818422745414724100032135120166539894733778097552425397759295816783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5272138646890853078525200293888320782494681023246846084486627315556826813178912219216716655748140260170233832818422745414724100032135120166539894733778097552425397759295816783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G001082P04AtanSeries.hi) = q11EdgeS004G001082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G001082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d0df62bf9939ad52 : q11EdgeS004G001082P04AtanPositive.lo = N3.frac (17889234331569643851447768333977077674434751790685080473401155011115790341005789433391889291951747091316442993179430348995505115427596975240563877244836846591059521972850195377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e04c2e6a28bad7be : q11EdgeS004G001082P04AtanPositive.hi = N3.frac (17889234331584172350823503155071368569518882506946526336040461255506030931760722471020243569175206346107599180342580641382401239831537005561977103341324265616929930018171323471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P04AtanPositive_exact : atanP q11EdgeS004G001082P04AtanMagnitude = q11EdgeS004G001082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G001082P04AtanMagnitude q11EdgeS004G001082P04AtanReduced q11EdgeS004G001082P04AtanShifted q11EdgeS004G001082P04AtanPositive
    q11EdgeS004G001082P04AtanReduced_exact q11EdgeS004G001082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P04AtanMagnitude = N3.frac (7977050433128166808979) (2980334365950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt7 : (1 : Int) * 2980334365950000000000 < (7977050433128166808979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4996716067178166808978 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G001082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G001082P04AtanShifted.lo = N3.frac (5272138646876324579223190412760370742677922371932199823753120391648591149145116611426307551954205288041436096309682629407258820971458061544431764297845382291598581476606409649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e921078aac9ec059
  have hBridge24 : q11EdgeS004G001082P04AtanShifted.hi = N3.frac (5272138646890853078525200293888320782494681023246846084486627315556826813178912219216716655748140260170233832818422745414724100032135120166539894733778097552425397759295816783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8ecb6bdf2eb2665
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5272138646890853078525200293888320782494681023246846084486627315556826813178912219216716655748140260170233832818422745414724100032135120166539894733778097552425397759295816783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17889234331569643851447768333977077674434751790685080473401155011115790341005789433391889291951747091316442993179430348995505115427596975240563877244836846591059521972850195377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082P04AtanShifted.hi) = N3.frac (17889234331569643851447768333977077674434751790685080473401155011115790341005789433391889291951747091316442993179430348995505115427596975240563877244836846591059521972850195377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5272138646876324579223190412760370742677922371932199823753120391648591149145116611426307551954205288041436096309682629407258820971458061544431764297845382291598581476606409649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17889234331584172350823503155071368569518882506946526336040461255506030931760722471020243569175206346107599180342580641382401239831537005561977103341324265616929930018171323471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082P04AtanShifted.lo) = N3.frac (17889234331584172350823503155071368569518882506946526336040461255506030931760722471020243569175206346107599180342580641382401239831537005561977103341324265616929930018171323471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G001082P04AtanPositive.lo = N3.frac (17889234331569643851447768333977077674434751790685080473401155011115790341005789433391889291951747091316442993179430348995505115427596975240563877244836846591059521972850195377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0df62bf9939ad52
  have hBridge46 : q11EdgeS004G001082P04AtanPositive.hi = N3.frac (17889234331584172350823503155071368569518882506946526336040461255506030931760722471020243569175206346107599180342580641382401239831537005561977103341324265616929930018171323471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e04c2e6a28bad7be
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (17889234331569643851447768333977077674434751790685080473401155011115790341005789433391889291951747091316442993179430348995505115427596975240563877244836846591059521972850195377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17889234331569643851447768333977077674434751790685080473401155011115790341005789433391889291951747091316442993179430348995505115427596975240563877244836846591059521972850195377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082P04AtanShifted.hi) = q11EdgeS004G001082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17889234331584172350823503155071368569518882506946526336040461255506030931760722471020243569175206346107599180342580641382401239831537005561977103341324265616929930018171323471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17889234331584172350823503155071368569518882506946526336040461255506030931760722471020243569175206346107599180342580641382401239831537005561977103341324265616929930018171323471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082P04AtanShifted.lo) = q11EdgeS004G001082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G001082P04AtanValue_exact : atanI q11EdgeS004G001082P04AtanArgument = q11EdgeS004G001082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G001082P04AtanArgument q11EdgeS004G001082P04AtanMagnitude q11EdgeS004G001082P04AtanPositive q11EdgeS004G001082P04AtanValue
    q11EdgeS004G001082P04AtanMagnitude_exact q11EdgeS004G001082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P04AtanArgument = N3.frac (7977050433128166808979) (2980334365950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt7 : (0 : Int) * 2980334365950000000000 ≤ (7977050433128166808979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7977050433128166808979 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G001082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082P04AtanPositive.lo = N3.frac (17889234331569643851447768333977077674434751790685080473401155011115790341005789433391889291951747091316442993179430348995505115427596975240563877244836846591059521972850195377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0df62bf9939ad52
  have hBridge10 : q11EdgeS004G001082P04AtanPositive.hi = N3.frac (17889234331584172350823503155071368569518882506946526336040461255506030931760722471020243569175206346107599180342580641382401239831537005561977103341324265616929930018171323471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e04c2e6a28bad7be
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1333973358849 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (17889234331569643851447768333977077674434751790685080473401155011115790341005789433391889291951747091316442993179430348995505115427596975240563877244836846591059521972850195377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2324075207588208238636392254306274974300913514494687978662661437946475485897204413216520453238222651433782422214056464849412526569034553379380725975696604872957197164899991552 rfl
  have hInt13 : (17889234331569643851447768333977077674434751790685080473401155011115790341005789433391889291951747091316442993179430348995505115427596975240563877244836846591059521972850195377 : Int) * 1099511627776 < ((1333973358849 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12420912785679962814838020735053645406858950581906297365564824529642559200007652119255169677643812624452386646438537875011606605541906199629337626550647587127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G001082P04AtanPositive.lo) = N3.frac (1333973358849) 1099511627776 := root129_rdn_cert (1333973358849 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1333973358851 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17889234331584172350823503155071368569518882506946526336040461255506030931760722471020243569175206346107599180342580641382401239831537005561977103341324265616929930018171323471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3553341212076830162669902899354954895724183039937814963309875979581721704624417762722477251392253652356707020007960240590293881041946494455066902489117018013317128443444330495 rfl
  have hInt17 : (17889234331584172350823503155071368569518882506946526336040461255506030931760722471020243569175206346107599180342580641382401239831537005561977103341324265616929930018171323471 : Int) * 1099511627776 ≤ (1333973358851 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11191646781191340890804510090004965485435681056463170380917609988007312981280438769749212879489781623529462048644634099270725251068994258553651450037227173986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G001082P04AtanPositive.hi) = N3.frac (1333973358851) 1099511627776 := root129_rup_cert (1333973358851 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G001082P04AtanValue.lo = N3.frac (1333973358849) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G001082P04AtanValue.hi = N3.frac (1333973358851) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1333973358849 : Int) * 1099511627776 = (1333973358849 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G001082P04AtanPositive.lo) = q11EdgeS004G001082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1333973358851 : Int) * 1099511627776 = (1333973358851 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G001082P04AtanPositive.hi) = q11EdgeS004G001082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G001082P04 : EV := ⟨⟨((-131113234801 : Rat) / 1099511627776), ((-65556617397 : Rat) / 549755813888)⟩, ⟨((1026743235763 : Rat) / 2199023255552), ((513371617885 : Rat) / 1099511627776)⟩, ⟨((1333973358849 : Rat) / 1099511627776), ((1333973358851 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G001082P04AtU_exact : edge q11EdgeS004G001082P04U q11EdgeS004G001082Y = q11EdgeS004G001082P04 := by
  refine q11Edge082_exact q11EdgeS004G001082P04U q11EdgeS004G001082Y q11EdgeS004G001082P04LogArgument q11EdgeS004G001082P04AtanArgument q11EdgeS004G001082P04LogValue q11EdgeS004G001082P04AtanValue q11EdgeS004G001082P04
    q11EdgeS004G001082P04LogArgument_exact q11EdgeS004G001082P04AtanArgument_exact q11EdgeS004G001082P04LogValue_exact q11EdgeS004G001082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P04U = N3.frac (7977050433128166808979) (5338757572619232605000) := rfl
  have hBridge5 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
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
  have hInt17 : 0 < (5338757572619232605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5338757572619232604999 rfl
  have hInt18 : (0 : Int) * 5338757572619232605000 ≤ (7977050433128166808979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7977050433128166808979 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G001082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1067751514523846521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067751514523846520 rfl
  have hInt22 : (0 : Int) * 1067751514523846521 ≤ (596066873190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 596066873190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G001082P04LogValue.lo = N3.frac (1026743235763) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G001082P04LogValue.hi = N3.frac (513371617885) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1026743235763 : Int) * (2199023255552 : Int) = (1026743235763 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P04LogValue.lo) = N3.frac (1026743235763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (513371617885 : Int) * (1099511627776 : Int) = (513371617885 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P04LogValue.hi) = N3.frac (513371617885) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G001082P04AtanValue.lo = N3.frac (1333973358849) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G001082P04AtanValue.hi = N3.frac (1333973358851) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1026743235763 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1172280019789 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1172280019789) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7977050433128166808979 : Int) * (-1172280019789 : Int) * (11740052057944037938735045672960000 : Int) = (-9351336839605338408003195102885431 : Int) * 5338757572619232605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9351336839605338408003195102885431) (11740052057944037938735045672960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (596066873190000000 : Int) * (1333973358849 : Int) * (9171915670268779639636754432 : Int) = (6212010382249103494986796875 : Int) * 1067751514523846521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G001082Y * q11EdgeS004G001082P04AtanValue.lo) = N3.frac (6212010382249103494986796875) (9171915670268779639636754432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9351336839605338408003195102885431 : Int) * 9171915670268779639636754432 + (6212010382249103494986796875 : Int) * 11740052057944037938735045672960000) * (11740052057944037938735045672960000 : Int) = (-1399963550326485934420095102885431 : Int) * 11740052057944037938735045672960000 * 9171915670268779639636754432 := rfl
  have hBridge57 : ((q11EdgeS004G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P04AtanValue.lo)) = N3.frac (-1399963550326485934420095102885431) (11740052057944037938735045672960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((513371617885 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-586140009891 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P04LogValue.hi) - (1 : Rat)) = N3.frac (-586140009891) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5870026028972018969367522836480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7977050433128166808979 : Int) * (-586140009891 : Int) * (5870026028972018969367522836480000 : Int) = (-4675668419774749527485648967611289 : Int) * 5338757572619232605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4675668419774749527485648967611289) (5870026028972018969367522836480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (596066873190000000 : Int) * (1333973358851 : Int) * (9171915670268779639636754432 : Int) = (6212010382258417039880390625 : Int) * 1067751514523846521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G001082Y * q11EdgeS004G001082P04AtanValue.hi) = N3.frac (6212010382258417039880390625) (9171915670268779639636754432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5870026028972018969367522836480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5870026028972018969367522836480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4675668419774749527485648967611289 : Int) * 9171915670268779639636754432 + (6212010382258417039880390625 : Int) * 5870026028972018969367522836480000) * (5870026028972018969367522836480000 : Int) = (-699981775129362621962198967611289 : Int) * 5870026028972018969367522836480000 * 9171915670268779639636754432 := rfl
  have hBridge77 : ((q11EdgeS004G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P04AtanValue.hi)) = N3.frac (-699981775129362621962198967611289) (5870026028972018969367522836480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11740052057944037938735045672960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-131113234801 : Int) * 11740052057944037938735045672960000 ≤ (-1399963550326485934420095102885431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2637257579212943067977103435628544 rfl
  have hInt80 : (-1399963550326485934420095102885431 : Int) * 1099511627776 < ((-131113234801 : Int)+1) * 11740052057944037938735045672960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9102794478731094870757942237331455 rfl
  have hBridge81 : (rdn ((q11EdgeS004G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P04AtanValue.lo))) = N3.frac (-131113234801) 1099511627776 := root129_rdn_cert (-131113234801 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5870026028972018969367522836480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-131113234794 : Int)-1) * 5870026028972018969367522836480000 < (-699981775129362621962198967611289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3350306168849220288251560498036735 rfl
  have hInt84 : (-699981775129362621962198967611289 : Int) * 1099511627776 ≤ (-131113234794 : Int) * 5870026028972018969367522836480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2519719860122798681115962338443264 rfl
  have hBridge85 : (rup ((q11EdgeS004G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P04AtanValue.hi))) = N3.frac (-131113234794) 1099511627776 := root129_rup_cert (-131113234794 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G001082P04.g.lo = N3.frac (-131113234801) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-131113234801 : Int) * 1099511627776 = (-131113234801 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P04AtanValue.lo))) = q11EdgeS004G001082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G001082P04.g.hi = N3.frac (-65556617397) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-131113234794 : Int) * 549755813888 = (-65556617397 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P04AtanValue.hi))) = q11EdgeS004G001082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G001082P04.l.lo = N3.frac (1026743235763) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1026743235763 : Int) * 2199023255552 = (1026743235763 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P04LogValue.lo) = q11EdgeS004G001082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G001082P04.l.hi = N3.frac (513371617885) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (513371617885 : Int) * 1099511627776 = (513371617885 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P04LogValue.hi) = q11EdgeS004G001082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G001082P04.a.lo = N3.frac (1333973358849) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1333973358849 : Int) * 1099511627776 = (1333973358849 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G001082P04AtanValue.lo = q11EdgeS004G001082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G001082P04.a.hi = N3.frac (1333973358851) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1333973358851 : Int) * 1099511627776 = (1333973358851 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G001082P04AtanValue.hi = q11EdgeS004G001082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G001082P04_exact : edge (q11EdgeS004G001082X - pinnedEdge 4) q11EdgeS004G001082Y = q11EdgeS004G001082P04 := by
  rw [q11EdgeS004G001082P04U_exact]
  exact q11EdgeS004G001082P04AtU_exact

end Li2Lean.P0.Q11Data
end
