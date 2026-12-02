/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G039.Coordinates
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
def q11EdgeS003G039082P07U : Rat := ((752160624964772070827 : Rat) / 663201360598516255625)
def q11EdgeS003G039082P07LogArgument : Rat := ((690952952694070937629716243243817904463929 : Rat) / 439836044699723189783437008247370344140625)
def q11EdgeS003G039082P07AtanArgument : Rat := ((752160624964772070827 : Rat) / 353846501956250000000)
theorem q11EdgeS003G039082P07U_exact : q11EdgeS003G039082X - pinnedEdge 7 = q11EdgeS003G039082P07U := by
  have hBridge1 : q11EdgeS003G039082X = N3.frac (11986097245104822867241) (5305610884788130045000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (663201360598516255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11986097245104822867241 : Int) * 32 - (36 : Int) * 5305610884788130045000) * (663201360598516255625 : Int) = (752160624964772070827 : Int) * 5305610884788130045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G039082X - pinnedEdge 7) = N3.frac (752160624964772070827) (663201360598516255625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G039082P07U = N3.frac (752160624964772070827) (663201360598516255625) := rfl
  have hInt9 : (663201360598516255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (663201360598516255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (752160624964772070827 : Int) * 663201360598516255625 = (752160624964772070827 : Int) * 663201360598516255625 := rfl
  have hBridge12 : (q11EdgeS003G039082X - pinnedEdge 7) = q11EdgeS003G039082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G039082P07LogArgument_exact : q11EdgeS003G039082P07U ^ 2 + q11EdgeS003G039082Y ^ 2 = q11EdgeS003G039082P07LogArgument := by
  have hBridge1 : q11EdgeS003G039082P07U = N3.frac (752160624964772070827) (663201360598516255625) := rfl
  have hInt2 : (663201360598516255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (663201360598516255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (439836044699723189783437008247370344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (752160624964772070827 : Int) * (752160624964772070827 : Int) * (439836044699723189783437008247370344140625 : Int) = (565745605747396502552802180743817904463929 : Int) * 663201360598516255625 * 663201360598516255625 := rfl
  have hBridge6 : (q11EdgeS003G039082P07U * q11EdgeS003G039082P07U) = N3.frac (565745605747396502552802180743817904463929) (439836044699723189783437008247370344140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P07U ^ 2) = (q11EdgeS003G039082P07U * q11EdgeS003G039082P07U) := pow_two q11EdgeS003G039082P07U
  have hBridge8 : (q11EdgeS003G039082P07U ^ 2) = N3.frac (565745605747396502552802180743817904463929) (439836044699723189783437008247370344140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt10 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1125980274431291365845598741113268081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (566154403130000000 : Int) * (566154403130000000 : Int) * (1125980274431291365845598741113268081 : Int) = (320530808183486553796900000000000000 : Int) * 1061122176957626009 * 1061122176957626009 := rfl
  have hBridge14 : (q11EdgeS003G039082Y * q11EdgeS003G039082Y) = N3.frac (320530808183486553796900000000000000) (1125980274431291365845598741113268081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G039082Y ^ 2) = (q11EdgeS003G039082Y * q11EdgeS003G039082Y) := pow_two q11EdgeS003G039082Y
  have hBridge16 : (q11EdgeS003G039082Y ^ 2) = N3.frac (320530808183486553796900000000000000) (1125980274431291365845598741113268081) := hBridge15.trans hBridge14
  have hInt17 : (439836044699723189783437008247370344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1125980274431291365845598741113268081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (439836044699723189783437008247370344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((565745605747396502552802180743817904463929 : Int) * 1125980274431291365845598741113268081 + (320530808183486553796900000000000000 : Int) * 439836044699723189783437008247370344140625) * (439836044699723189783437008247370344140625 : Int) = (690952952694070937629716243243817904463929 : Int) * 439836044699723189783437008247370344140625 * 1125980274431291365845598741113268081 := rfl
  have hBridge21 : ((q11EdgeS003G039082P07U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = N3.frac (690952952694070937629716243243817904463929) (439836044699723189783437008247370344140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G039082P07LogArgument = N3.frac (690952952694070937629716243243817904463929) (439836044699723189783437008247370344140625) := rfl
  have hInt23 : (439836044699723189783437008247370344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (439836044699723189783437008247370344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (690952952694070937629716243243817904463929 : Int) * 439836044699723189783437008247370344140625 = (690952952694070937629716243243817904463929 : Int) * 439836044699723189783437008247370344140625 := rfl
  have hBridge26 : ((q11EdgeS003G039082P07U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = q11EdgeS003G039082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G039082P07AtanArgument_exact : q11EdgeS003G039082P07U / q11EdgeS003G039082Y = q11EdgeS003G039082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G039082P07U = N3.frac (752160624964772070827) (663201360598516255625) := rfl
  have hBridge2 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt3 : (663201360598516255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353846501956250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (566154403130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (752160624964772070827 : Int) * 1061122176957626009 * (353846501956250000000 : Int) = (752160624964772070827 : Int) * 663201360598516255625 * (566154403130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G039082P07U / q11EdgeS003G039082Y) = N3.frac (752160624964772070827) (353846501956250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G039082P07AtanArgument = N3.frac (752160624964772070827) (353846501956250000000) := rfl
  have hInt10 : (353846501956250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (353846501956250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (752160624964772070827 : Int) * 353846501956250000000 = (752160624964772070827 : Int) * 353846501956250000000 := rfl
  have hBridge13 : (q11EdgeS003G039082P07U / q11EdgeS003G039082Y) = q11EdgeS003G039082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G039082P07LogK : Int := 1
def q11EdgeS003G039082P07LogDown : Rat := ((53976846521 : Rat) / 68719476736)
def q11EdgeS003G039082P07LogUp : Rat := ((863629544337 : Rat) / 1099511627776)
def q11EdgeS003G039082P07LogY : Rat := ((-14742630215 : Rat) / 122696323257)
theorem q11EdgeS003G039082P07LogK_exact : logRed q11EdgeS003G039082P07LogArgument = q11EdgeS003G039082P07LogK := by
  have hBridge1 : q11EdgeS003G039082P07LogArgument = N3.frac (690952952694070937629716243243817904463929) (439836044699723189783437008247370344140625) := rfl
  have hInt2 : (439836044699723189783437008247370344140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-49275583806303938455833247758410499650831 : Int) * 690952952694070937629716243243817904463929 + (77408640189855000854667655702497008190680 : Int) * 439836044699723189783437008247370344140625 = 1 := rfl
  have hBridge4 : q11EdgeS003G039082P07LogArgument.num = (690952952694070937629716243243817904463929 : Int) ∧ q11EdgeS003G039082P07LogArgument.den = (439836044699723189783437008247370344140625 : Nat) := N3.canonical hInt2 (-49275583806303938455833247758410499650831) (77408640189855000854667655702497008190680) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 690952952694070937629716243243817904463929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (690952952694070937629716243243817904463929 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 690952952694070937629716243243817904463929 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 439836044699723189783437008247370344140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (439836044699723189783437008247370344140625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 439836044699723189783437008247370344140625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (439836044699723189783437008247370344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (439836044699723189783437008247370344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (690952952694070937629716243243817904463929 : Int) * 1 * (439836044699723189783437008247370344140625 : Int) = (690952952694070937629716243243817904463929 : Int) * 439836044699723189783437008247370344140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G039082P07LogArgument / pow2z (0 : Int)) = N3.frac (690952952694070937629716243243817904463929) (439836044699723189783437008247370344140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (439836044699723189783437008247370344140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 439836044699723189783437008247370344140624 rfl
  have hInt41 : (4 : Int) * 439836044699723189783437008247370344140625 < (690952952694070937629716243243817904463929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313514679283320053755400696741972336829286 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G039082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G039082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G039082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 690952952694070937629716243243817904463929 : Int) - (Nat.log2 439836044699723189783437008247370344140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G039082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G039082P07LogDown_exact : rdn (q11EdgeS003G039082P07LogArgument / pow2z q11EdgeS003G039082P07LogK) = q11EdgeS003G039082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G039082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G039082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P07LogArgument = N3.frac (690952952694070937629716243243817904463929) (439836044699723189783437008247370344140625) := rfl
  have hInt10 : (439836044699723189783437008247370344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (879672089399446379566874016494740688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (690952952694070937629716243243817904463929 : Int) * 1 * (879672089399446379566874016494740688281250 : Int) = (690952952694070937629716243243817904463929 : Int) * 439836044699723189783437008247370344140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P07LogArgument / pow2z q11EdgeS003G039082P07LogK) = N3.frac (690952952694070937629716243243817904463929) (879672089399446379566874016494740688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (879672089399446379566874016494740688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (863629544336 : Int) * 879672089399446379566874016494740688281250 ≤ (690952952694070937629716243243817904463929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150528501259569852726738025252878953991904 rfl
  have hInt18 : (690952952694070937629716243243817904463929 : Int) * 1099511627776 < ((863629544336 : Int)+1) * 879672089399446379566874016494740688281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 729143588139876526840135991241861734289345 rfl
  have hBridge19 : (rdn (q11EdgeS003G039082P07LogArgument / pow2z q11EdgeS003G039082P07LogK)) = N3.frac (863629544336) 1099511627776 := root129_rdn_cert (863629544336 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082P07LogDown = N3.frac (53976846521) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (863629544336 : Int) * 68719476736 = (53976846521 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G039082P07LogArgument / pow2z q11EdgeS003G039082P07LogK)) = q11EdgeS003G039082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082P07LogUp_exact : rup (q11EdgeS003G039082P07LogArgument / pow2z q11EdgeS003G039082P07LogK) = q11EdgeS003G039082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G039082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G039082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P07LogArgument = N3.frac (690952952694070937629716243243817904463929) (439836044699723189783437008247370344140625) := rfl
  have hInt10 : (439836044699723189783437008247370344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (879672089399446379566874016494740688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (690952952694070937629716243243817904463929 : Int) * 1 * (879672089399446379566874016494740688281250 : Int) = (690952952694070937629716243243817904463929 : Int) * 439836044699723189783437008247370344140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P07LogArgument / pow2z q11EdgeS003G039082P07LogK) = N3.frac (690952952694070937629716243243817904463929) (879672089399446379566874016494740688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (879672089399446379566874016494740688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((863629544337 : Int)-1) * 879672089399446379566874016494740688281250 < (690952952694070937629716243243817904463929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150528501259569852726738025252878953991903 rfl
  have hInt18 : (690952952694070937629716243243817904463929 : Int) * 1099511627776 ≤ (863629544337 : Int) * 879672089399446379566874016494740688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 729143588139876526840135991241861734289346 rfl
  have hBridge19 : (rup (q11EdgeS003G039082P07LogArgument / pow2z q11EdgeS003G039082P07LogK)) = N3.frac (863629544337) 1099511627776 := root129_rup_cert (863629544337 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082P07LogUp = N3.frac (863629544337) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (863629544337 : Int) * 1099511627776 = (863629544337 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G039082P07LogArgument / pow2z q11EdgeS003G039082P07LogK)) = q11EdgeS003G039082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082P07LogY_exact : logCoordinate q11EdgeS003G039082P07LogDown = q11EdgeS003G039082P07LogY := by
  have hBridge1 : q11EdgeS003G039082P07LogDown = N3.frac (53976846521) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((53976846521 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-14742630215 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS003G039082P07LogDown - (1 : Rat)) = N3.frac (-14742630215) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((53976846521 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (122696323257 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS003G039082P07LogDown + (1 : Rat)) = N3.frac (122696323257) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-14742630215 : Int) * 68719476736 * (122696323257 : Int) = (-14742630215 : Int) * 68719476736 * (122696323257 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G039082P07LogDown - (1 : Rat)) / (q11EdgeS003G039082P07LogDown + (1 : Rat))) = N3.frac (-14742630215) (122696323257) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G039082P07LogDown = ((q11EdgeS003G039082P07LogDown - (1 : Rat)) / (q11EdgeS003G039082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G039082P07LogDown = N3.frac (-14742630215) (122696323257) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G039082P07LogY = N3.frac (-14742630215) (122696323257) := rfl
  have hInt23 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-14742630215 : Int) * 122696323257 = (-14742630215 : Int) * 122696323257 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G039082P07LogDown = q11EdgeS003G039082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G039082P07LogH0 : Rat := ((2215877044912942101640796644558906175578959301231355206264578377547922885388469724979189308602558315254011235924 : Rat) / 2205171894604621961559960853292503386200849377646140863680137982513644184190231968245402587341925485301346054599)
def q11EdgeS003G039082P07LogH1 : Rat := ((49254149550927594520332704408289100556836171304620434456463863577181935375019957145399197 : Rat) / 146480343975081738494925251316664961812071181684267327584643827369811552329694036900680951)
def q11EdgeS003G039082P07LogH2 : Rat := ((9831556729965005664232346676805481895734354090518551335416689550624 : Rat) / 48650382366008985245516215267094631349153323621754575736108511404995)
def q11EdgeS003G039082P07LogH3 : Rat := ((93381663949115520074891374669225648069851893 : Rat) / 646328275897962788547184471812644499423934551)
def q11EdgeS003G039082P07LogH4 : Rat := ((2068572487154996401044 : Rat) / 18399807238738736663171)
def q11EdgeS003G039082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082P07LogP1 : Rat := ((217345145656230946225 : Rat) / 15054387740786239088049)
def q11EdgeS003G039082P07LogP2 : Rat := ((47238912340328245752158710033358841750625 : Rat) / 226634590249935003776285464142096123174626401)
def q11EdgeS003G039082P07LogP3 : Rat := ((10267148283250568064332002832246779418888118502607679235140625 : Rat) / 3411844997096734030205033278471571549161401916330840376298518981649)
def q11EdgeS003G039082P07LogP4 : Rat := ((2231514839097216220224513083340443839735937855492254563851295710443241614687890625 : Rat) / 51363237497755934277441321890259142453583401369808023958251731675128726141581025926212801)
def q11EdgeS003G039082P07LogP5 : Rat := ((485008917737625222856943553614376053332155919674339867604651150218874827270825776597696947893056640625 : Rat) / 773242092913308999508038221284384304252245885668127315835892539322966142508263157696439868288727118222549915249)
def q11EdgeS003G039082P07LogP6 : Rat := ((105414333870255087032024697196970403395781177765369494690940852089179579589194426439131483519700969321508595009863525390625 : Rat) / 11640686284214013042998736823343186684131110705527432730286789235809567742470741501686371193367182266392380519320898102452755998759201)
theorem q11EdgeS003G039082P07LogH6_exact : hsum (q11EdgeS003G039082P07LogY ^ 2) 6 0 = q11EdgeS003G039082P07LogH6 := by
  have hBridge1 : q11EdgeS003G039082P07LogY = N3.frac (-14742630215) (122696323257) := rfl
  have hInt2 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14742630215 : Int) * (-14742630215 : Int) * (15054387740786239088049 : Int) = (217345145656230946225 : Int) * 122696323257 * 122696323257 := rfl
  have hBridge6 : (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) = N3.frac (217345145656230946225) (15054387740786239088049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P07LogY ^ 2) = (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) := pow_two q11EdgeS003G039082P07LogY
  have hBridge8 : (q11EdgeS003G039082P07LogY ^ 2) = N3.frac (217345145656230946225) (15054387740786239088049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G039082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G039082P07LogH5_exact : hsum (q11EdgeS003G039082P07LogY ^ 2) 5 1 = q11EdgeS003G039082P07LogH5 := by
  have hBridge1 : q11EdgeS003G039082P07LogY = N3.frac (-14742630215) (122696323257) := rfl
  have hInt2 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14742630215 : Int) * (-14742630215 : Int) * (15054387740786239088049 : Int) = (217345145656230946225 : Int) * 122696323257 * 122696323257 := rfl
  have hBridge6 : (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) = N3.frac (217345145656230946225) (15054387740786239088049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P07LogY ^ 2) = (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) := pow_two q11EdgeS003G039082P07LogY
  have hBridge8 : (q11EdgeS003G039082P07LogY ^ 2) = N3.frac (217345145656230946225) (15054387740786239088049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (217345145656230946225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15054387740786239088049 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G039082P07LogY ^ 2) * q11EdgeS003G039082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082P07LogY ^ 2) * q11EdgeS003G039082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082P07LogY ^ 2) * q11EdgeS003G039082P07LogH6)) = q11EdgeS003G039082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P07LogY ^ 2) 5 0 q11EdgeS003G039082P07LogH6 q11EdgeS003G039082P07LogH5 q11EdgeS003G039082P07LogH6_exact hBridge32
theorem q11EdgeS003G039082P07LogH4_exact : hsum (q11EdgeS003G039082P07LogY ^ 2) 4 2 = q11EdgeS003G039082P07LogH4 := by
  have hBridge1 : q11EdgeS003G039082P07LogY = N3.frac (-14742630215) (122696323257) := rfl
  have hInt2 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14742630215 : Int) * (-14742630215 : Int) * (15054387740786239088049 : Int) = (217345145656230946225 : Int) * 122696323257 * 122696323257 := rfl
  have hBridge6 : (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) = N3.frac (217345145656230946225) (15054387740786239088049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P07LogY ^ 2) = (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) := pow_two q11EdgeS003G039082P07LogY
  have hBridge8 : (q11EdgeS003G039082P07LogY ^ 2) = N3.frac (217345145656230946225) (15054387740786239088049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P07LogH4 = N3.frac (2068572487154996401044) (18399807238738736663171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165598265148648629968539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (217345145656230946225 : Int) * (1 : Int) * (165598265148648629968539 : Int) = (217345145656230946225 : Int) * 15054387740786239088049 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G039082P07LogY ^ 2) * q11EdgeS003G039082P07LogH5) = N3.frac (217345145656230946225) (165598265148648629968539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165598265148648629968539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18399807238738736663171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165598265148648629968539 + (217345145656230946225 : Int) * 9) * (18399807238738736663171 : Int) = (2068572487154996401044 : Int) * 9 * 165598265148648629968539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082P07LogY ^ 2) * q11EdgeS003G039082P07LogH5)) = N3.frac (2068572487154996401044) (18399807238738736663171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18399807238738736663171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18399807238738736663171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2068572487154996401044 : Int) * 18399807238738736663171 = (2068572487154996401044 : Int) * 18399807238738736663171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082P07LogY ^ 2) * q11EdgeS003G039082P07LogH5)) = q11EdgeS003G039082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P07LogY ^ 2) 4 1 q11EdgeS003G039082P07LogH5 q11EdgeS003G039082P07LogH4 q11EdgeS003G039082P07LogH5_exact hBridge32
theorem q11EdgeS003G039082P07LogH3_exact : hsum (q11EdgeS003G039082P07LogY ^ 2) 3 3 = q11EdgeS003G039082P07LogH3 := by
  have hBridge1 : q11EdgeS003G039082P07LogY = N3.frac (-14742630215) (122696323257) := rfl
  have hInt2 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14742630215 : Int) * (-14742630215 : Int) * (15054387740786239088049 : Int) = (217345145656230946225 : Int) * 122696323257 * 122696323257 := rfl
  have hBridge6 : (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) = N3.frac (217345145656230946225) (15054387740786239088049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P07LogY ^ 2) = (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) := pow_two q11EdgeS003G039082P07LogY
  have hBridge8 : (q11EdgeS003G039082P07LogY ^ 2) = N3.frac (217345145656230946225) (15054387740786239088049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P07LogH3 = N3.frac (93381663949115520074891374669225648069851893) (646328275897962788547184471812644499423934551) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P07LogH4 = N3.frac (2068572487154996401044) (18399807238738736663171) := rfl
  have hInt19 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18399807238738736663171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92332610842566112649597781687520642774847793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (217345145656230946225 : Int) * (2068572487154996401044 : Int) * (92332610842566112649597781687520642774847793 : Int) = (149864729507058203613370425957857899286300 : Int) * 15054387740786239088049 * 18399807238738736663171 := rfl
  have hBridge23 : ((q11EdgeS003G039082P07LogY ^ 2) * q11EdgeS003G039082P07LogH4) = N3.frac (149864729507058203613370425957857899286300) (92332610842566112649597781687520642774847793) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92332610842566112649597781687520642774847793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (646328275897962788547184471812644499423934551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92332610842566112649597781687520642774847793 + (149864729507058203613370425957857899286300 : Int) * 7) * (646328275897962788547184471812644499423934551 : Int) = (93381663949115520074891374669225648069851893 : Int) * 7 * 92332610842566112649597781687520642774847793 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082P07LogY ^ 2) * q11EdgeS003G039082P07LogH4)) = N3.frac (93381663949115520074891374669225648069851893) (646328275897962788547184471812644499423934551) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (646328275897962788547184471812644499423934551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (646328275897962788547184471812644499423934551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93381663949115520074891374669225648069851893 : Int) * 646328275897962788547184471812644499423934551 = (93381663949115520074891374669225648069851893 : Int) * 646328275897962788547184471812644499423934551 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082P07LogY ^ 2) * q11EdgeS003G039082P07LogH4)) = q11EdgeS003G039082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P07LogY ^ 2) 3 2 q11EdgeS003G039082P07LogH4 q11EdgeS003G039082P07LogH3 q11EdgeS003G039082P07LogH4_exact hBridge32
theorem q11EdgeS003G039082P07LogH2_exact : hsum (q11EdgeS003G039082P07LogY ^ 2) 2 4 = q11EdgeS003G039082P07LogH2 := by
  have hBridge1 : q11EdgeS003G039082P07LogY = N3.frac (-14742630215) (122696323257) := rfl
  have hInt2 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14742630215 : Int) * (-14742630215 : Int) * (15054387740786239088049 : Int) = (217345145656230946225 : Int) * 122696323257 * 122696323257 := rfl
  have hBridge6 : (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) = N3.frac (217345145656230946225) (15054387740786239088049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P07LogY ^ 2) = (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) := pow_two q11EdgeS003G039082P07LogY
  have hBridge8 : (q11EdgeS003G039082P07LogY ^ 2) = N3.frac (217345145656230946225) (15054387740786239088049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P07LogH2 = N3.frac (9831556729965005664232346676805481895734354090518551335416689550624) (48650382366008985245516215267094631349153323621754575736108511404995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P07LogH3 = N3.frac (93381663949115520074891374669225648069851893) (646328275897962788547184471812644499423934551) := rfl
  have hInt19 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (646328275897962788547184471812644499423934551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9730076473201797049103243053418926269830664724350915147221702280999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (217345145656230946225 : Int) * (93381663949115520074891374669225648069851893 : Int) * (9730076473201797049103243053418926269830664724350915147221702280999 : Int) = (20296051352641723025820724677311125180737873233527237638997453925 : Int) * 15054387740786239088049 * 646328275897962788547184471812644499423934551 := rfl
  have hBridge23 : ((q11EdgeS003G039082P07LogY ^ 2) * q11EdgeS003G039082P07LogH3) = N3.frac (20296051352641723025820724677311125180737873233527237638997453925) (9730076473201797049103243053418926269830664724350915147221702280999) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9730076473201797049103243053418926269830664724350915147221702280999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48650382366008985245516215267094631349153323621754575736108511404995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9730076473201797049103243053418926269830664724350915147221702280999 + (20296051352641723025820724677311125180737873233527237638997453925 : Int) * 5) * (48650382366008985245516215267094631349153323621754575736108511404995 : Int) = (9831556729965005664232346676805481895734354090518551335416689550624 : Int) * 5 * 9730076473201797049103243053418926269830664724350915147221702280999 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082P07LogY ^ 2) * q11EdgeS003G039082P07LogH3)) = N3.frac (9831556729965005664232346676805481895734354090518551335416689550624) (48650382366008985245516215267094631349153323621754575736108511404995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48650382366008985245516215267094631349153323621754575736108511404995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48650382366008985245516215267094631349153323621754575736108511404995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9831556729965005664232346676805481895734354090518551335416689550624 : Int) * 48650382366008985245516215267094631349153323621754575736108511404995 = (9831556729965005664232346676805481895734354090518551335416689550624 : Int) * 48650382366008985245516215267094631349153323621754575736108511404995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082P07LogY ^ 2) * q11EdgeS003G039082P07LogH3)) = q11EdgeS003G039082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P07LogY ^ 2) 2 3 q11EdgeS003G039082P07LogH3 q11EdgeS003G039082P07LogH2 q11EdgeS003G039082P07LogH3_exact hBridge32
theorem q11EdgeS003G039082P07LogH1_exact : hsum (q11EdgeS003G039082P07LogY ^ 2) 1 5 = q11EdgeS003G039082P07LogH1 := by
  have hBridge1 : q11EdgeS003G039082P07LogY = N3.frac (-14742630215) (122696323257) := rfl
  have hInt2 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14742630215 : Int) * (-14742630215 : Int) * (15054387740786239088049 : Int) = (217345145656230946225 : Int) * 122696323257 * 122696323257 := rfl
  have hBridge6 : (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) = N3.frac (217345145656230946225) (15054387740786239088049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P07LogY ^ 2) = (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) := pow_two q11EdgeS003G039082P07LogY
  have hBridge8 : (q11EdgeS003G039082P07LogY ^ 2) = N3.frac (217345145656230946225) (15054387740786239088049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P07LogH1 = N3.frac (49254149550927594520332704408289100556836171304620434456463863577181935375019957145399197) (146480343975081738494925251316664961812071181684267327584643827369811552329694036900680951) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P07LogH2 = N3.frac (9831556729965005664232346676805481895734354090518551335416689550624) (48650382366008985245516215267094631349153323621754575736108511404995) := rfl
  have hInt19 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48650382366008985245516215267094631349153323621754575736108511404995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146480343975081738494925251316664961812071181684267327584643827369811552329694036900680951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (217345145656230946225 : Int) * (9831556729965005664232346676805481895734354090518551335416689550624 : Int) * (146480343975081738494925251316664961812071181684267327584643827369811552329694036900680951 : Int) = (427368225900348355357620636067446619479110743197991928249254453911417931788611511838880 : Int) * 15054387740786239088049 * 48650382366008985245516215267094631349153323621754575736108511404995 := rfl
  have hBridge23 : ((q11EdgeS003G039082P07LogY ^ 2) * q11EdgeS003G039082P07LogH2) = N3.frac (427368225900348355357620636067446619479110743197991928249254453911417931788611511838880) (146480343975081738494925251316664961812071181684267327584643827369811552329694036900680951) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146480343975081738494925251316664961812071181684267327584643827369811552329694036900680951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (146480343975081738494925251316664961812071181684267327584643827369811552329694036900680951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 146480343975081738494925251316664961812071181684267327584643827369811552329694036900680951 + (427368225900348355357620636067446619479110743197991928249254453911417931788611511838880 : Int) * 3) * (146480343975081738494925251316664961812071181684267327584643827369811552329694036900680951 : Int) = (49254149550927594520332704408289100556836171304620434456463863577181935375019957145399197 : Int) * 3 * 146480343975081738494925251316664961812071181684267327584643827369811552329694036900680951 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082P07LogY ^ 2) * q11EdgeS003G039082P07LogH2)) = N3.frac (49254149550927594520332704408289100556836171304620434456463863577181935375019957145399197) (146480343975081738494925251316664961812071181684267327584643827369811552329694036900680951) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (146480343975081738494925251316664961812071181684267327584643827369811552329694036900680951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (146480343975081738494925251316664961812071181684267327584643827369811552329694036900680951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49254149550927594520332704408289100556836171304620434456463863577181935375019957145399197 : Int) * 146480343975081738494925251316664961812071181684267327584643827369811552329694036900680951 = (49254149550927594520332704408289100556836171304620434456463863577181935375019957145399197 : Int) * 146480343975081738494925251316664961812071181684267327584643827369811552329694036900680951 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082P07LogY ^ 2) * q11EdgeS003G039082P07LogH2)) = q11EdgeS003G039082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P07LogY ^ 2) 1 4 q11EdgeS003G039082P07LogH2 q11EdgeS003G039082P07LogH1 q11EdgeS003G039082P07LogH2_exact hBridge32
theorem q11EdgeS003G039082P07LogH0_exact : hsum (q11EdgeS003G039082P07LogY ^ 2) 0 6 = q11EdgeS003G039082P07LogH0 := by
  have hBridge1 : q11EdgeS003G039082P07LogY = N3.frac (-14742630215) (122696323257) := rfl
  have hInt2 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14742630215 : Int) * (-14742630215 : Int) * (15054387740786239088049 : Int) = (217345145656230946225 : Int) * 122696323257 * 122696323257 := rfl
  have hBridge6 : (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) = N3.frac (217345145656230946225) (15054387740786239088049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P07LogY ^ 2) = (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) := pow_two q11EdgeS003G039082P07LogY
  have hBridge8 : (q11EdgeS003G039082P07LogY ^ 2) = N3.frac (217345145656230946225) (15054387740786239088049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P07LogH0 = N3.frac (2215877044912942101640796644558906175578959301231355206264578377547922885388469724979189308602558315254011235924) (2205171894604621961559960853292503386200849377646140863680137982513644184190231968245402587341925485301346054599) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P07LogH1 = N3.frac (49254149550927594520332704408289100556836171304620434456463863577181935375019957145399197) (146480343975081738494925251316664961812071181684267327584643827369811552329694036900680951) := rfl
  have hInt19 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (146480343975081738494925251316664961812071181684267327584643827369811552329694036900680951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2205171894604621961559960853292503386200849377646140863680137982513644184190231968245402587341925485301346054599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (217345145656230946225 : Int) * (49254149550927594520332704408289100556836171304620434456463863577181935375019957145399197 : Int) * (2205171894604621961559960853292503386200849377646140863680137982513644184190231968245402587341925485301346054599 : Int) = (10705150308320140080835791266402789378109923585214342584440395034278701198237756733786721260632829952665181325 : Int) * 15054387740786239088049 * 146480343975081738494925251316664961812071181684267327584643827369811552329694036900680951 := rfl
  have hBridge23 : ((q11EdgeS003G039082P07LogY ^ 2) * q11EdgeS003G039082P07LogH1) = N3.frac (10705150308320140080835791266402789378109923585214342584440395034278701198237756733786721260632829952665181325) (2205171894604621961559960853292503386200849377646140863680137982513644184190231968245402587341925485301346054599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2205171894604621961559960853292503386200849377646140863680137982513644184190231968245402587341925485301346054599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2205171894604621961559960853292503386200849377646140863680137982513644184190231968245402587341925485301346054599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2205171894604621961559960853292503386200849377646140863680137982513644184190231968245402587341925485301346054599 + (10705150308320140080835791266402789378109923585214342584440395034278701198237756733786721260632829952665181325 : Int) * 1) * (2205171894604621961559960853292503386200849377646140863680137982513644184190231968245402587341925485301346054599 : Int) = (2215877044912942101640796644558906175578959301231355206264578377547922885388469724979189308602558315254011235924 : Int) * 1 * 2205171894604621961559960853292503386200849377646140863680137982513644184190231968245402587341925485301346054599 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082P07LogY ^ 2) * q11EdgeS003G039082P07LogH1)) = N3.frac (2215877044912942101640796644558906175578959301231355206264578377547922885388469724979189308602558315254011235924) (2205171894604621961559960853292503386200849377646140863680137982513644184190231968245402587341925485301346054599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2205171894604621961559960853292503386200849377646140863680137982513644184190231968245402587341925485301346054599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2205171894604621961559960853292503386200849377646140863680137982513644184190231968245402587341925485301346054599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2215877044912942101640796644558906175578959301231355206264578377547922885388469724979189308602558315254011235924 : Int) * 2205171894604621961559960853292503386200849377646140863680137982513644184190231968245402587341925485301346054599 = (2215877044912942101640796644558906175578959301231355206264578377547922885388469724979189308602558315254011235924 : Int) * 2205171894604621961559960853292503386200849377646140863680137982513644184190231968245402587341925485301346054599 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082P07LogY ^ 2) * q11EdgeS003G039082P07LogH1)) = q11EdgeS003G039082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P07LogY ^ 2) 0 5 q11EdgeS003G039082P07LogH1 q11EdgeS003G039082P07LogH0 q11EdgeS003G039082P07LogH1_exact hBridge32
theorem q11EdgeS003G039082P07LogP0_exact : (q11EdgeS003G039082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G039082P07LogP0 := by
  have hBridge1 : q11EdgeS003G039082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G039082P07LogP1_exact : (q11EdgeS003G039082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G039082P07LogP1 := by
  have hBridge1 : q11EdgeS003G039082P07LogP1 = N3.frac (217345145656230946225) (15054387740786239088049) := rfl
  have hBridge2 : q11EdgeS003G039082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082P07LogY = N3.frac (-14742630215) (122696323257) := rfl
  have hInt4 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14742630215 : Int) * (-14742630215 : Int) * (15054387740786239088049 : Int) = (217345145656230946225 : Int) * 122696323257 * 122696323257 := rfl
  have hBridge8 : (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) = N3.frac (217345145656230946225) (15054387740786239088049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P07LogY ^ 2) = (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) := pow_two q11EdgeS003G039082P07LogY
  have hBridge10 : (q11EdgeS003G039082P07LogY ^ 2) = N3.frac (217345145656230946225) (15054387740786239088049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (217345145656230946225 : Int) * (15054387740786239088049 : Int) = (217345145656230946225 : Int) * 1 * 15054387740786239088049 := rfl
  have hBridge15 : (q11EdgeS003G039082P07LogP0 * (q11EdgeS003G039082P07LogY ^ 2)) = N3.frac (217345145656230946225) (15054387740786239088049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (217345145656230946225 : Int) * 15054387740786239088049 = (217345145656230946225 : Int) * 15054387740786239088049 := rfl
  have hBridge19 : (q11EdgeS003G039082P07LogP0 * (q11EdgeS003G039082P07LogY ^ 2)) = q11EdgeS003G039082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P07LogY ^ 2) 0 q11EdgeS003G039082P07LogP0 q11EdgeS003G039082P07LogP1 q11EdgeS003G039082P07LogP0_exact hBridge19
theorem q11EdgeS003G039082P07LogP2_exact : (q11EdgeS003G039082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G039082P07LogP2 := by
  have hBridge1 : q11EdgeS003G039082P07LogP2 = N3.frac (47238912340328245752158710033358841750625) (226634590249935003776285464142096123174626401) := rfl
  have hBridge2 : q11EdgeS003G039082P07LogP1 = N3.frac (217345145656230946225) (15054387740786239088049) := rfl
  have hBridge3 : q11EdgeS003G039082P07LogY = N3.frac (-14742630215) (122696323257) := rfl
  have hInt4 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14742630215 : Int) * (-14742630215 : Int) * (15054387740786239088049 : Int) = (217345145656230946225 : Int) * 122696323257 * 122696323257 := rfl
  have hBridge8 : (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) = N3.frac (217345145656230946225) (15054387740786239088049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P07LogY ^ 2) = (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) := pow_two q11EdgeS003G039082P07LogY
  have hBridge10 : (q11EdgeS003G039082P07LogY ^ 2) = N3.frac (217345145656230946225) (15054387740786239088049) := hBridge9.trans hBridge8
  have hInt11 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (226634590249935003776285464142096123174626401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (217345145656230946225 : Int) * (217345145656230946225 : Int) * (226634590249935003776285464142096123174626401 : Int) = (47238912340328245752158710033358841750625 : Int) * 15054387740786239088049 * 15054387740786239088049 := rfl
  have hBridge15 : (q11EdgeS003G039082P07LogP1 * (q11EdgeS003G039082P07LogY ^ 2)) = N3.frac (47238912340328245752158710033358841750625) (226634590249935003776285464142096123174626401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (226634590249935003776285464142096123174626401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (226634590249935003776285464142096123174626401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47238912340328245752158710033358841750625 : Int) * 226634590249935003776285464142096123174626401 = (47238912340328245752158710033358841750625 : Int) * 226634590249935003776285464142096123174626401 := rfl
  have hBridge19 : (q11EdgeS003G039082P07LogP1 * (q11EdgeS003G039082P07LogY ^ 2)) = q11EdgeS003G039082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P07LogY ^ 2) 1 q11EdgeS003G039082P07LogP1 q11EdgeS003G039082P07LogP2 q11EdgeS003G039082P07LogP1_exact hBridge19
theorem q11EdgeS003G039082P07LogP3_exact : (q11EdgeS003G039082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G039082P07LogP3 := by
  have hBridge1 : q11EdgeS003G039082P07LogP3 = N3.frac (10267148283250568064332002832246779418888118502607679235140625) (3411844997096734030205033278471571549161401916330840376298518981649) := rfl
  have hBridge2 : q11EdgeS003G039082P07LogP2 = N3.frac (47238912340328245752158710033358841750625) (226634590249935003776285464142096123174626401) := rfl
  have hBridge3 : q11EdgeS003G039082P07LogY = N3.frac (-14742630215) (122696323257) := rfl
  have hInt4 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14742630215 : Int) * (-14742630215 : Int) * (15054387740786239088049 : Int) = (217345145656230946225 : Int) * 122696323257 * 122696323257 := rfl
  have hBridge8 : (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) = N3.frac (217345145656230946225) (15054387740786239088049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P07LogY ^ 2) = (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) := pow_two q11EdgeS003G039082P07LogY
  have hBridge10 : (q11EdgeS003G039082P07LogY ^ 2) = N3.frac (217345145656230946225) (15054387740786239088049) := hBridge9.trans hBridge8
  have hInt11 : (226634590249935003776285464142096123174626401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3411844997096734030205033278471571549161401916330840376298518981649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47238912340328245752158710033358841750625 : Int) * (217345145656230946225 : Int) * (3411844997096734030205033278471571549161401916330840376298518981649 : Int) = (10267148283250568064332002832246779418888118502607679235140625 : Int) * 226634590249935003776285464142096123174626401 * 15054387740786239088049 := rfl
  have hBridge15 : (q11EdgeS003G039082P07LogP2 * (q11EdgeS003G039082P07LogY ^ 2)) = N3.frac (10267148283250568064332002832246779418888118502607679235140625) (3411844997096734030205033278471571549161401916330840376298518981649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3411844997096734030205033278471571549161401916330840376298518981649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3411844997096734030205033278471571549161401916330840376298518981649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10267148283250568064332002832246779418888118502607679235140625 : Int) * 3411844997096734030205033278471571549161401916330840376298518981649 = (10267148283250568064332002832246779418888118502607679235140625 : Int) * 3411844997096734030205033278471571549161401916330840376298518981649 := rfl
  have hBridge19 : (q11EdgeS003G039082P07LogP2 * (q11EdgeS003G039082P07LogY ^ 2)) = q11EdgeS003G039082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P07LogY ^ 2) 2 q11EdgeS003G039082P07LogP2 q11EdgeS003G039082P07LogP3 q11EdgeS003G039082P07LogP2_exact hBridge19
theorem q11EdgeS003G039082P07LogP4_exact : (q11EdgeS003G039082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G039082P07LogP4 := by
  have hBridge1 : q11EdgeS003G039082P07LogP4 = N3.frac (2231514839097216220224513083340443839735937855492254563851295710443241614687890625) (51363237497755934277441321890259142453583401369808023958251731675128726141581025926212801) := rfl
  have hBridge2 : q11EdgeS003G039082P07LogP3 = N3.frac (10267148283250568064332002832246779418888118502607679235140625) (3411844997096734030205033278471571549161401916330840376298518981649) := rfl
  have hBridge3 : q11EdgeS003G039082P07LogY = N3.frac (-14742630215) (122696323257) := rfl
  have hInt4 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14742630215 : Int) * (-14742630215 : Int) * (15054387740786239088049 : Int) = (217345145656230946225 : Int) * 122696323257 * 122696323257 := rfl
  have hBridge8 : (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) = N3.frac (217345145656230946225) (15054387740786239088049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P07LogY ^ 2) = (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) := pow_two q11EdgeS003G039082P07LogY
  have hBridge10 : (q11EdgeS003G039082P07LogY ^ 2) = N3.frac (217345145656230946225) (15054387740786239088049) := hBridge9.trans hBridge8
  have hInt11 : (3411844997096734030205033278471571549161401916330840376298518981649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51363237497755934277441321890259142453583401369808023958251731675128726141581025926212801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10267148283250568064332002832246779418888118502607679235140625 : Int) * (217345145656230946225 : Int) * (51363237497755934277441321890259142453583401369808023958251731675128726141581025926212801 : Int) = (2231514839097216220224513083340443839735937855492254563851295710443241614687890625 : Int) * 3411844997096734030205033278471571549161401916330840376298518981649 * 15054387740786239088049 := rfl
  have hBridge15 : (q11EdgeS003G039082P07LogP3 * (q11EdgeS003G039082P07LogY ^ 2)) = N3.frac (2231514839097216220224513083340443839735937855492254563851295710443241614687890625) (51363237497755934277441321890259142453583401369808023958251731675128726141581025926212801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51363237497755934277441321890259142453583401369808023958251731675128726141581025926212801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51363237497755934277441321890259142453583401369808023958251731675128726141581025926212801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2231514839097216220224513083340443839735937855492254563851295710443241614687890625 : Int) * 51363237497755934277441321890259142453583401369808023958251731675128726141581025926212801 = (2231514839097216220224513083340443839735937855492254563851295710443241614687890625 : Int) * 51363237497755934277441321890259142453583401369808023958251731675128726141581025926212801 := rfl
  have hBridge19 : (q11EdgeS003G039082P07LogP3 * (q11EdgeS003G039082P07LogY ^ 2)) = q11EdgeS003G039082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P07LogY ^ 2) 3 q11EdgeS003G039082P07LogP3 q11EdgeS003G039082P07LogP4 q11EdgeS003G039082P07LogP3_exact hBridge19
theorem q11EdgeS003G039082P07LogP5_exact : (q11EdgeS003G039082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G039082P07LogP5 := by
  have hBridge1 : q11EdgeS003G039082P07LogP5 = N3.frac (485008917737625222856943553614376053332155919674339867604651150218874827270825776597696947893056640625) (773242092913308999508038221284384304252245885668127315835892539322966142508263157696439868288727118222549915249) := rfl
  have hBridge2 : q11EdgeS003G039082P07LogP4 = N3.frac (2231514839097216220224513083340443839735937855492254563851295710443241614687890625) (51363237497755934277441321890259142453583401369808023958251731675128726141581025926212801) := rfl
  have hBridge3 : q11EdgeS003G039082P07LogY = N3.frac (-14742630215) (122696323257) := rfl
  have hInt4 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14742630215 : Int) * (-14742630215 : Int) * (15054387740786239088049 : Int) = (217345145656230946225 : Int) * 122696323257 * 122696323257 := rfl
  have hBridge8 : (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) = N3.frac (217345145656230946225) (15054387740786239088049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P07LogY ^ 2) = (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) := pow_two q11EdgeS003G039082P07LogY
  have hBridge10 : (q11EdgeS003G039082P07LogY ^ 2) = N3.frac (217345145656230946225) (15054387740786239088049) := hBridge9.trans hBridge8
  have hInt11 : (51363237497755934277441321890259142453583401369808023958251731675128726141581025926212801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (773242092913308999508038221284384304252245885668127315835892539322966142508263157696439868288727118222549915249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2231514839097216220224513083340443839735937855492254563851295710443241614687890625 : Int) * (217345145656230946225 : Int) * (773242092913308999508038221284384304252245885668127315835892539322966142508263157696439868288727118222549915249 : Int) = (485008917737625222856943553614376053332155919674339867604651150218874827270825776597696947893056640625 : Int) * 51363237497755934277441321890259142453583401369808023958251731675128726141581025926212801 * 15054387740786239088049 := rfl
  have hBridge15 : (q11EdgeS003G039082P07LogP4 * (q11EdgeS003G039082P07LogY ^ 2)) = N3.frac (485008917737625222856943553614376053332155919674339867604651150218874827270825776597696947893056640625) (773242092913308999508038221284384304252245885668127315835892539322966142508263157696439868288727118222549915249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (773242092913308999508038221284384304252245885668127315835892539322966142508263157696439868288727118222549915249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (773242092913308999508038221284384304252245885668127315835892539322966142508263157696439868288727118222549915249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (485008917737625222856943553614376053332155919674339867604651150218874827270825776597696947893056640625 : Int) * 773242092913308999508038221284384304252245885668127315835892539322966142508263157696439868288727118222549915249 = (485008917737625222856943553614376053332155919674339867604651150218874827270825776597696947893056640625 : Int) * 773242092913308999508038221284384304252245885668127315835892539322966142508263157696439868288727118222549915249 := rfl
  have hBridge19 : (q11EdgeS003G039082P07LogP4 * (q11EdgeS003G039082P07LogY ^ 2)) = q11EdgeS003G039082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P07LogY ^ 2) 4 q11EdgeS003G039082P07LogP4 q11EdgeS003G039082P07LogP5 q11EdgeS003G039082P07LogP4_exact hBridge19
theorem q11EdgeS003G039082P07LogP6_exact : (q11EdgeS003G039082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G039082P07LogP6 := by
  have hBridge1 : q11EdgeS003G039082P07LogP6 = N3.frac (105414333870255087032024697196970403395781177765369494690940852089179579589194426439131483519700969321508595009863525390625) (11640686284214013042998736823343186684131110705527432730286789235809567742470741501686371193367182266392380519320898102452755998759201) := rfl
  have hBridge2 : q11EdgeS003G039082P07LogP5 = N3.frac (485008917737625222856943553614376053332155919674339867604651150218874827270825776597696947893056640625) (773242092913308999508038221284384304252245885668127315835892539322966142508263157696439868288727118222549915249) := rfl
  have hBridge3 : q11EdgeS003G039082P07LogY = N3.frac (-14742630215) (122696323257) := rfl
  have hInt4 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14742630215 : Int) * (-14742630215 : Int) * (15054387740786239088049 : Int) = (217345145656230946225 : Int) * 122696323257 * 122696323257 := rfl
  have hBridge8 : (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) = N3.frac (217345145656230946225) (15054387740786239088049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P07LogY ^ 2) = (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) := pow_two q11EdgeS003G039082P07LogY
  have hBridge10 : (q11EdgeS003G039082P07LogY ^ 2) = N3.frac (217345145656230946225) (15054387740786239088049) := hBridge9.trans hBridge8
  have hInt11 : (773242092913308999508038221284384304252245885668127315835892539322966142508263157696439868288727118222549915249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11640686284214013042998736823343186684131110705527432730286789235809567742470741501686371193367182266392380519320898102452755998759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (485008917737625222856943553614376053332155919674339867604651150218874827270825776597696947893056640625 : Int) * (217345145656230946225 : Int) * (11640686284214013042998736823343186684131110705527432730286789235809567742470741501686371193367182266392380519320898102452755998759201 : Int) = (105414333870255087032024697196970403395781177765369494690940852089179579589194426439131483519700969321508595009863525390625 : Int) * 773242092913308999508038221284384304252245885668127315835892539322966142508263157696439868288727118222549915249 * 15054387740786239088049 := rfl
  have hBridge15 : (q11EdgeS003G039082P07LogP5 * (q11EdgeS003G039082P07LogY ^ 2)) = N3.frac (105414333870255087032024697196970403395781177765369494690940852089179579589194426439131483519700969321508595009863525390625) (11640686284214013042998736823343186684131110705527432730286789235809567742470741501686371193367182266392380519320898102452755998759201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11640686284214013042998736823343186684131110705527432730286789235809567742470741501686371193367182266392380519320898102452755998759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11640686284214013042998736823343186684131110705527432730286789235809567742470741501686371193367182266392380519320898102452755998759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105414333870255087032024697196970403395781177765369494690940852089179579589194426439131483519700969321508595009863525390625 : Int) * 11640686284214013042998736823343186684131110705527432730286789235809567742470741501686371193367182266392380519320898102452755998759201 = (105414333870255087032024697196970403395781177765369494690940852089179579589194426439131483519700969321508595009863525390625 : Int) * 11640686284214013042998736823343186684131110705527432730286789235809567742470741501686371193367182266392380519320898102452755998759201 := rfl
  have hBridge19 : (q11EdgeS003G039082P07LogP5 * (q11EdgeS003G039082P07LogY ^ 2)) = q11EdgeS003G039082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P07LogY ^ 2) 5 q11EdgeS003G039082P07LogP5 q11EdgeS003G039082P07LogP6 q11EdgeS003G039082P07LogP5_exact hBridge19
def q11EdgeS003G039082P07LogPositive : QI := ⟨((496616091279 : Rat) / 1099511627776), ((248308045643 : Rat) / 549755813888)⟩
theorem q11EdgeS003G039082P07LogPositive_exact : logPos q11EdgeS003G039082P07LogArgument q11EdgeS003G039082P07LogK = q11EdgeS003G039082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G039082P07LogArgument q11EdgeS003G039082P07LogK q11EdgeS003G039082P07LogDown q11EdgeS003G039082P07LogUp q11EdgeS003G039082P07LogY q11EdgeS003G039082P07LogH0 q11EdgeS003G039082P07LogP6 q11EdgeS003G039082P07LogPositive
    q11EdgeS003G039082P07LogDown_exact q11EdgeS003G039082P07LogUp_exact q11EdgeS003G039082P07LogY_exact q11EdgeS003G039082P07LogH0_exact q11EdgeS003G039082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P07LogDown = N3.frac (53976846521) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G039082P07LogUp = N3.frac (863629544337) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G039082P07LogY = N3.frac (-14742630215) (122696323257) := rfl
  have hBridge7 : q11EdgeS003G039082P07LogH0 = N3.frac (2215877044912942101640796644558906175578959301231355206264578377547922885388469724979189308602558315254011235924) (2205171894604621961559960853292503386200849377646140863680137982513644184190231968245402587341925485301346054599) := rfl
  have hBridge8 : q11EdgeS003G039082P07LogP6 = N3.frac (105414333870255087032024697196970403395781177765369494690940852089179579589194426439131483519700969321508595009863525390625) (11640686284214013042998736823343186684131110705527432730286789235809567742470741501686371193367182266392380519320898102452755998759201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (53976846521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53976846520 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G039082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (122696323257 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122696323256 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-14742630215 : Int) * 1 < (0 : Int) * 122696323257 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14742630214 rfl
  have hBridge16 : q11EdgeS003G039082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G039082P07LogY) = N3.frac (14742630215) (122696323257) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-14742630215) (122696323257))
  have hInt18 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2205171894604621961559960853292503386200849377646140863680137982513644184190231968245402587341925485301346054599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (270566483617659830401842384843842548248066528367638169168655380552857900236482750357653274960609065733340557572300475508943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-14742630215 : Int) * (2215877044912942101640796644558906175578959301231355206264578377547922885388469724979189308602558315254011235924 : Int) * (270566483617659830401842384843842548248066528367638169168655380552857900236482750357653274960609065733340557572300475508943 : Int) = (-32667855875058452272195209688744745531440460512588663969273730473073685540618035780090936547209035644763281446682655843660 : Int) * 122696323257 * 2205171894604621961559960853292503386200849377646140863680137982513644184190231968245402587341925485301346054599 := rfl
  have hBridge22 : (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogH0) = N3.frac (-32667855875058452272195209688744745531440460512588663969273730473073685540618035780090936547209035644763281446682655843660) (270566483617659830401842384843842548248066528367638169168655380552857900236482750357653274960609065733340557572300475508943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (270566483617659830401842384843842548248066528367638169168655380552857900236482750357653274960609065733340557572300475508943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (270566483617659830401842384843842548248066528367638169168655380552857900236482750357653274960609065733340557572300475508943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-32667855875058452272195209688744745531440460512588663969273730473073685540618035780090936547209035644763281446682655843660 : Int) * (270566483617659830401842384843842548248066528367638169168655380552857900236482750357653274960609065733340557572300475508943 : Int) = (-65335711750116904544390419377489491062880921025177327938547460946147371081236071560181873094418071289526562893365311687320 : Int) * 1 * 270566483617659830401842384843842548248066528367638169168655380552857900236482750357653274960609065733340557572300475508943 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogH0)) = N3.frac (-65335711750116904544390419377489491062880921025177327938547460946147371081236071560181873094418071289526562893365311687320) (270566483617659830401842384843842548248066528367638169168655380552857900236482750357653274960609065733340557572300475508943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11640686284214013042998736823343186684131110705527432730286789235809567742470741501686371193367182266392380519320898102452755998759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1428269407261248720492987253919584936844648711295847222956589986393518723823629827155396610572672649652517407400346447694101254594304816799037657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14742630215 : Int) * (105414333870255087032024697196970403395781177765369494690940852089179579589194426439131483519700969321508595009863525390625 : Int) * (1428269407261248720492987253919584936844648711295847222956589986393518723823629827155396610572672649652517407400346447694101254594304816799037657 : Int) = (1554084543609720535835781973522281675563382194852022493069946692787784744612655038731134667295318058084060662174612232450247802734375 : Int) * 122696323257 * 11640686284214013042998736823343186684131110705527432730286789235809567742470741501686371193367182266392380519320898102452755998759201 := rfl
  have hBridge32 : ((-q11EdgeS003G039082P07LogY) * q11EdgeS003G039082P07LogP6) = N3.frac (1554084543609720535835781973522281675563382194852022493069946692787784744612655038731134667295318058084060662174612232450247802734375) (1428269407261248720492987253919584936844648711295847222956589986393518723823629827155396610572672649652517407400346447694101254594304816799037657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (122696323257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-14742630215 : Int) * (-14742630215 : Int) * (15054387740786239088049 : Int) = (217345145656230946225 : Int) * 122696323257 * 122696323257 := rfl
  have hBridge37 : (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) = N3.frac (217345145656230946225) (15054387740786239088049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G039082P07LogY ^ 2) = (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogY) := pow_two q11EdgeS003G039082P07LogY
  have hBridge39 : (q11EdgeS003G039082P07LogY ^ 2) = N3.frac (217345145656230946225) (15054387740786239088049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 15054387740786239088049 - (217345145656230946225 : Int) * 1) * (15054387740786239088049 : Int) = (14837042595130008141824 : Int) * 1 * 15054387740786239088049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G039082P07LogY ^ 2)) = N3.frac (14837042595130008141824) (15054387740786239088049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1428269407261248720492987253919584936844648711295847222956589986393518723823629827155396610572672649652517407400346447694101254594304816799037657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15054387740786239088049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1407649012217449869857469120780666366685176833805648770770623334364841588667451923369692839860249841381011607608557273715006451143985014329311232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14837042595130008141824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1554084543609720535835781973522281675563382194852022493069946692787784744612655038731134667295318058084060662174612232450247802734375 : Int) * 15054387740786239088049 * (1407649012217449869857469120780666366685176833805648770770623334364841588667451923369692839860249841381011607608557273715006451143985014329311232 : Int) = (1554084543609720535835781973522281675563382194852022493069946692787784744612655038731134667295318058084060662174612232450247802734375 : Int) * 1428269407261248720492987253919584936844648711295847222956589986393518723823629827155396610572672649652517407400346447694101254594304816799037657 * (14837042595130008141824 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G039082P07LogY) * q11EdgeS003G039082P07LogP6) / ((1 : Rat) - (q11EdgeS003G039082P07LogY ^ 2))) = N3.frac (1554084543609720535835781973522281675563382194852022493069946692787784744612655038731134667295318058084060662174612232450247802734375) (1407649012217449869857469120780666366685176833805648770770623334364841588667451923369692839860249841381011607608557273715006451143985014329311232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1407649012217449869857469120780666366685176833805648770770623334364841588667451923369692839860249841381011607608557273715006451143985014329311232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (703824506108724934928734560390333183342588416902824385385311667182420794333725961684846419930124920690505803804278636857503225571992507164655616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1554084543609720535835781973522281675563382194852022493069946692787784744612655038731134667295318058084060662174612232450247802734375 : Int) * (703824506108724934928734560390333183342588416902824385385311667182420794333725961684846419930124920690505803804278636857503225571992507164655616 : Int) = (1554084543609720535835781973522281675563382194852022493069946692787784744612655038731134667295318058084060662174612232450247802734375 : Int) * 1 * 1407649012217449869857469120780666366685176833805648770770623334364841588667451923369692839860249841381011607608557273715006451143985014329311232 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G039082P07LogY) * q11EdgeS003G039082P07LogP6) / ((1 : Rat) - (q11EdgeS003G039082P07LogY ^ 2)))) = N3.frac (1554084543609720535835781973522281675563382194852022493069946692787784744612655038731134667295318058084060662174612232450247802734375) (703824506108724934928734560390333183342588416902824385385311667182420794333725961684846419930124920690505803804278636857503225571992507164655616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G039082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G039082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G039082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G039082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((863629544337 : Int) * 68719476736 - (53976846521 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS003G039082P07LogUp - q11EdgeS003G039082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (863629544336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (53976846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (863629544336 : Int) = (1 : Int) * 1099511627776 * (53976846521 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G039082P07LogUp - q11EdgeS003G039082P07LogDown) / q11EdgeS003G039082P07LogDown) = N3.frac (1) (863629544336) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (270566483617659830401842384843842548248066528367638169168655380552857900236482750357653274960609065733340557572300475508943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (703824506108724934928734560390333183342588416902824385385311667182420794333725961684846419930124920690505803804278636857503225571992507164655616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (54194486970371819989512561150055655117379308101517477674668998373046401163696899049733174334619618893168946892929455038027748369043423051678482432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-65335711750116904544390419377489491062880921025177327938547460946147371081236071560181873094418071289526562893365311687320 : Int) * 703824506108724934928734560390333183342588416902824385385311667182420794333725961684846419930124920690505803804278636857503225571992507164655616 - (1554084543609720535835781973522281675563382194852022493069946692787784744612655038731134667295318058084060662174612232450247802734375 : Int) * 270566483617659830401842384843842548248066528367638169168655380552857900236482750357653274960609065733340557572300475508943) * (54194486970371819989512561150055655117379308101517477674668998373046401163696899049733174334619618893168946892929455038027748369043423051678482432 : Int) = (-13086747966084543736217635663501566439908251481860936181028498175134752248818629898405253246265009967362500573207298609775544879348144435393914555 : Int) * 270566483617659830401842384843842548248066528367638169168655380552857900236482750357653274960609065733340557572300475508943 * 703824506108724934928734560390333183342588416902824385385311667182420794333725961684846419930124920690505803804278636857503225571992507164655616 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082P07LogY) * q11EdgeS003G039082P07LogP6) / ((1 : Rat) - (q11EdgeS003G039082P07LogY ^ 2))))) = N3.frac (-13086747966084543736217635663501566439908251481860936181028498175134752248818629898405253246265009967362500573207298609775544879348144435393914555) (54194486970371819989512561150055655117379308101517477674668998373046401163696899049733174334619618893168946892929455038027748369043423051678482432) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G039082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (54194486970371819989512561150055655117379308101517477674668998373046401163696899049733174334619618893168946892929455038027748369043423051678482432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (25841945157228384012943535399463489111604360628851641499838351427577210027550172352663600127515611120781396337952353972448229012033187414016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-13086747966084543736217635663501566439908251481860936181028498175134752248818629898405253246265009967362500573207298609775544879348144435393914555 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 54194486970371819989512561150055655117379308101517477674668998373046401163696899049733174334619618893168946892929455038027748369043423051678482432) * (25841945157228384012943535399463489111604360628851641499838351427577210027550172352663600127515611120781396337952353972448229012033187414016000000000000000000000 : Int) = (11672023715649307068014645255948116538968959851517035159558703596278605787276997921546242381206136138534766113915739118760874812710542970828941552353515618604297 : Int) * 54194486970371819989512561150055655117379308101517477674668998373046401163696899049733174334619618893168946892929455038027748369043423051678482432 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082P07LogY) * q11EdgeS003G039082P07LogP6) / ((1 : Rat) - (q11EdgeS003G039082P07LogY ^ 2))))) + ((q11EdgeS003G039082P07LogK : Rat) * L2.lo)) = N3.frac (11672023715649307068014645255948116538968959851517035159558703596278605787276997921546242381206136138534766113915739118760874812710542970828941552353515618604297) (25841945157228384012943535399463489111604360628851641499838351427577210027550172352663600127515611120781396337952353972448229012033187414016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (270566483617659830401842384843842548248066528367638169168655380552857900236482750357653274960609065733340557572300475508943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (703824506108724934928734560390333183342588416902824385385311667182420794333725961684846419930124920690505803804278636857503225571992507164655616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (54194486970371819989512561150055655117379308101517477674668998373046401163696899049733174334619618893168946892929455038027748369043423051678482432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-65335711750116904544390419377489491062880921025177327938547460946147371081236071560181873094418071289526562893365311687320 : Int) * 703824506108724934928734560390333183342588416902824385385311667182420794333725961684846419930124920690505803804278636857503225571992507164655616 + (1554084543609720535835781973522281675563382194852022493069946692787784744612655038731134667295318058084060662174612232450247802734375 : Int) * 270566483617659830401842384843842548248066528367638169168655380552857900236482750357653274960609065733340557572300475508943) * (54194486970371819989512561150055655117379308101517477674668998373046401163696899049733174334619618893168946892929455038027748369043423051678482432 : Int) = (-13086747965845214716501738700982856015985820103824175323021286711201980458129311047734904370300415228599021592262353267800654595550806273772820805 : Int) * 270566483617659830401842384843842548248066528367638169168655380552857900236482750357653274960609065733340557572300475508943 * 703824506108724934928734560390333183342588416902824385385311667182420794333725961684846419930124920690505803804278636857503225571992507164655616 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P07LogY) * q11EdgeS003G039082P07LogP6) / ((1 : Rat) - (q11EdgeS003G039082P07LogY ^ 2))))) = N3.frac (-13086747965845214716501738700982856015985820103824175323021286711201980458129311047734904370300415228599021592262353267800654595550806273772820805) (54194486970371819989512561150055655117379308101517477674668998373046401163696899049733174334619618893168946892929455038027748369043423051678482432) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (54194486970371819989512561150055655117379308101517477674668998373046401163696899049733174334619618893168946892929455038027748369043423051678482432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (863629544336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (54194486970371819989512561150055655117379308101517477674668998373046401163696899049733174334619618893168946892929455038027748369043423051678482432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13086747965845214716501738700982856015985820103824175323021286711201980458129311047734904370300415228599021592262353267800654595550806273772820805 : Int) * 863629544336 + (1 : Int) * 54194486970371819989512561150055655117379308101517477674668998373046401163696899049733174334619618893168946892929455038027748369043423051678482432) * (54194486970371819989512561150055655117379308101517477674668998373046401163696899049733174334619618893168946892929455038027748369043423051678482432 : Int) = (-13086747965782462709781033989042899758609068813992442939954438552329583178269787257368954470042285560158813564481799422414069067869813680184301893 : Int) * 54194486970371819989512561150055655117379308101517477674668998373046401163696899049733174334619618893168946892929455038027748369043423051678482432 * 863629544336 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P07LogY) * q11EdgeS003G039082P07LogP6) / ((1 : Rat) - (q11EdgeS003G039082P07LogY ^ 2))))) + ((q11EdgeS003G039082P07LogUp - q11EdgeS003G039082P07LogDown) / q11EdgeS003G039082P07LogDown)) = N3.frac (-13086747965782462709781033989042899758609068813992442939954438552329583178269787257368954470042285560158813564481799422414069067869813680184301893) (54194486970371819989512561150055655117379308101517477674668998373046401163696899049733174334619618893168946892929455038027748369043423051678482432) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G039082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (54194486970371819989512561150055655117379308101517477674668998373046401163696899049733174334619618893168946892929455038027748369043423051678482432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (25841945157228384012943535399463489111604360628851641499838351427577210027550172352663600127515611120781396337952353972448229012033187414016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13086747965782462709781033989042899758609068813992442939954438552329583178269787257368954470042285560158813564481799422414069067869813680184301893 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 54194486970371819989512561150055655117379308101517477674668998373046401163696899049733174334619618893168946892929455038027748369043423051678482432) * (25841945157228384012943535399463489111604360628851641499838351427577210027550172352663600127515611120781396337952353972448229012033187414016000000000000000000000 : Int) = (11672023715793350526233599419227191446886314067624665362897059104561594596969147865570016135987106381155911449618691888161778876112366114906071112046395973987063 : Int) * 54194486970371819989512561150055655117379308101517477674668998373046401163696899049733174334619618893168946892929455038027748369043423051678482432 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P07LogY) * q11EdgeS003G039082P07LogP6) / ((1 : Rat) - (q11EdgeS003G039082P07LogY ^ 2))))) + ((q11EdgeS003G039082P07LogUp - q11EdgeS003G039082P07LogDown) / q11EdgeS003G039082P07LogDown)) + ((q11EdgeS003G039082P07LogK : Rat) * L2.hi)) = N3.frac (11672023715793350526233599419227191446886314067624665362897059104561594596969147865570016135987106381155911449618691888161778876112366114906071112046395973987063) (25841945157228384012943535399463489111604360628851641499838351427577210027550172352663600127515611120781396337952353972448229012033187414016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (25841945157228384012943535399463489111604360628851641499838351427577210027550172352663600127515611120781396337952353972448229012033187414016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (496616091279 : Int) * 25841945157228384012943535399463489111604360628851641499838351427577210027550172352663600127515611120781396337952353972448229012033187414016000000000000000000000 ≤ (11672023715649307068014645255948116538968959851517035159558703596278605787276997921546242381206136138534766113915739118760874812710542970828941552353515618604297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4602217497613456561781925686774606886865955247106880670031292310735477479309083709148284024378311905317611440661295283358846396640590312914281607850183698153472 rfl
  have hInt115 : (11672023715649307068014645255948116538968959851517035159558703596278605787276997921546242381206136138534766113915739118760874812710542970828941552353515618604297 : Int) * 1099511627776 < ((496616091279 : Int)+1) * 25841945157228384012943535399463489111604360628851641499838351427577210027550172352663600127515611120781396337952353972448229012033187414016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21239727659614927451161609712688882224738405381744760829807059116841732548241088643515316103137299215463784897291058689089382615392597101101718392149816301846527 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082P07LogY) * q11EdgeS003G039082P07LogP6) / ((1 : Rat) - (q11EdgeS003G039082P07LogY ^ 2))))) + ((q11EdgeS003G039082P07LogK : Rat) * L2.lo))) = N3.frac (496616091279) 1099511627776 := root129_rdn_cert (496616091279 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (25841945157228384012943535399463489111604360628851641499838351427577210027550172352663600127515611120781396337952353972448229012033187414016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((496616091286 : Int)-1) * 25841945157228384012943535399463489111604360628851641499838351427577210027550172352663600127515611120781396337952353972448229012033187414016000000000000000000000 < (11672023715793350526233599419227191446886314067624665362897059104561594596969147865570016135987106381155911449618691888161778876112366114906071112046395973987063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7928003771049690367428451053641116448916755160414165878206060740280687716654813954738737072277806116852802106582362525620745434756361300383319792768591895461887 rfl
  have hInt119 : (11672023715793350526233599419227191446886314067624665362897059104561594596969147865570016135987106381155911449618691888161778876112366114906071112046395973987063 : Int) * 1099511627776 ≤ (496616091286 : Int) * 25841945157228384012943535399463489111604360628851641499838351427577210027550172352663600127515611120781396337952353972448229012033187414016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17913941386178693645515084345822372662687605468437475621632290687296522310895358397924863055237805003928594231369991446827483577276826113632680207231408104538112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P07LogY) * q11EdgeS003G039082P07LogP6) / ((1 : Rat) - (q11EdgeS003G039082P07LogY ^ 2))))) + ((q11EdgeS003G039082P07LogUp - q11EdgeS003G039082P07LogDown) / q11EdgeS003G039082P07LogDown)) + ((q11EdgeS003G039082P07LogK : Rat) * L2.hi))) = N3.frac (496616091286) 1099511627776 := root129_rup_cert (496616091286 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G039082P07LogPositive.lo = N3.frac (496616091279) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G039082P07LogPositive.hi = N3.frac (248308045643) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (496616091279 : Int) * 1099511627776 = (496616091279 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082P07LogY) * q11EdgeS003G039082P07LogP6) / ((1 : Rat) - (q11EdgeS003G039082P07LogY ^ 2))))) + ((q11EdgeS003G039082P07LogK : Rat) * L2.lo))) = q11EdgeS003G039082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (496616091286 : Int) * 549755813888 = (248308045643 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G039082P07LogY * q11EdgeS003G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P07LogY) * q11EdgeS003G039082P07LogP6) / ((1 : Rat) - (q11EdgeS003G039082P07LogY ^ 2))))) + ((q11EdgeS003G039082P07LogUp - q11EdgeS003G039082P07LogDown) / q11EdgeS003G039082P07LogDown)) + ((q11EdgeS003G039082P07LogK : Rat) * L2.hi))) = q11EdgeS003G039082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G039082P07LogValue : QI := ⟨((496616091279 : Rat) / 1099511627776), ((248308045643 : Rat) / 549755813888)⟩
theorem q11EdgeS003G039082P07LogValue_exact : logI q11EdgeS003G039082P07LogArgument = q11EdgeS003G039082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G039082P07LogArgument q11EdgeS003G039082P07LogK q11EdgeS003G039082P07LogPositive q11EdgeS003G039082P07LogValue q11EdgeS003G039082P07LogK_exact q11EdgeS003G039082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P07LogArgument = N3.frac (690952952694070937629716243243817904463929) (439836044699723189783437008247370344140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (439836044699723189783437008247370344140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 439836044699723189783437008247370344140624 rfl
  have hInt7 : (0 : Int) * 439836044699723189783437008247370344140625 < (690952952694070937629716243243817904463929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 690952952694070937629716243243817904463928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G039082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082P07LogPositive.lo = N3.frac (496616091279) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G039082P07LogPositive.hi = N3.frac (248308045643) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G039082P07LogValue.lo = N3.frac (496616091279) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G039082P07LogValue.hi = N3.frac (248308045643) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (496616091279 : Int) * 1099511627776 = (496616091279 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G039082P07LogPositive.lo = q11EdgeS003G039082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (248308045643 : Int) * 549755813888 = (248308045643 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G039082P07LogPositive.hi = q11EdgeS003G039082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G039082P07AtanMagnitude : Rat := ((752160624964772070827 : Rat) / 353846501956250000000)
def q11EdgeS003G039082P07AtanReduced : Rat := ((353846501956250000000 : Rat) / 752160624964772070827)
def q11EdgeS003G039082P07AtanRatio : Rat := ((-44467621052272070827 : Rat) / 1858167751885794141654)
def q11EdgeS003G039082P07AtanDown : Rat := ((-26312299499 : Rat) / 1099511627776)
def q11EdgeS003G039082P07AtanUp : Rat := ((-13156149749 : Rat) / 549755813888)
def q11EdgeS003G039082P07AtanIndex : Nat := 2
theorem q11EdgeS003G039082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G039082P07AtanArgument = q11EdgeS003G039082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G039082P07AtanArgument = N3.frac (752160624964772070827) (353846501956250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (353846501956250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353846501956249999999 rfl
  have hInt5 : (0 : Int) * 353846501956250000000 ≤ (752160624964772070827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 752160624964772070827 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G039082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G039082P07AtanMagnitude = N3.frac (752160624964772070827) (353846501956250000000) := rfl
  have hInt8 : (353846501956250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (353846501956250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (752160624964772070827 : Int) * 353846501956250000000 = (752160624964772070827 : Int) * 353846501956250000000 := rfl
  have hBridge11 : q11EdgeS003G039082P07AtanArgument = q11EdgeS003G039082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G039082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G039082P07AtanMagnitude = q11EdgeS003G039082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G039082P07AtanMagnitude = N3.frac (752160624964772070827) (353846501956250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (353846501956250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353846501956249999999 rfl
  have hInt5 : (1 : Int) * 353846501956250000000 < (752160624964772070827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398314123008522070826 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G039082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (353846501956250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (752160624964772070827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (752160624964772070827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 353846501956250000000 * (752160624964772070827 : Int) = (353846501956250000000 : Int) * 1 * (752160624964772070827 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G039082P07AtanMagnitude) = N3.frac (353846501956250000000) (752160624964772070827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G039082P07AtanReduced = N3.frac (353846501956250000000) (752160624964772070827) := rfl
  have hInt14 : (752160624964772070827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (752160624964772070827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (353846501956250000000 : Int) * 752160624964772070827 = (353846501956250000000 : Int) * 752160624964772070827 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G039082P07AtanMagnitude) = q11EdgeS003G039082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G039082P07AtanIndex_exact : atIdx q11EdgeS003G039082P07AtanReduced = q11EdgeS003G039082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G039082P07AtanReduced = N3.frac (353846501956250000000) (752160624964772070827) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (752160624964772070827 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752160624964772070826 rfl
  have hInt12 : (1 : Int) * 752160624964772070827 ≤ (353846501956250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2078611390685227929173 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G039082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (752160624964772070827 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752160624964772070826 rfl
  have hInt24 : (3 : Int) * 752160624964772070827 ≤ (353846501956250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 574290140755683787519 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G039082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (752160624964772070827 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752160624964772070826 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (353846501956250000000 : Int) * 8 < (5 : Int) * 752160624964772070827 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 930031109173860354134 rfl
  have hBridge37 : q11EdgeS003G039082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G039082P07AtanIndex]
theorem q11EdgeS003G039082P07AtanRatio_exact : (q11EdgeS003G039082P07AtanReduced - (q11EdgeS003G039082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G039082P07AtanReduced * ((q11EdgeS003G039082P07AtanIndex : Rat) / 4)) = q11EdgeS003G039082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G039082P07AtanReduced = N3.frac (353846501956250000000) (752160624964772070827) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G039082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G039082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G039082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G039082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (752160624964772070827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1504321249929544141654 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((353846501956250000000 : Int) * 2 - (1 : Int) * 752160624964772070827) * (1504321249929544141654 : Int) = (-44467621052272070827 : Int) * 752160624964772070827 * 2 := rfl
  have hBridge16 : (q11EdgeS003G039082P07AtanReduced - ((q11EdgeS003G039082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-44467621052272070827) (1504321249929544141654) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (752160624964772070827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (752160624964772070827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (353846501956250000000 : Int) * (1 : Int) * (752160624964772070827 : Int) = (176923250978125000000 : Int) * 752160624964772070827 * 2 := rfl
  have hBridge22 : (q11EdgeS003G039082P07AtanReduced * ((q11EdgeS003G039082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (176923250978125000000) (752160624964772070827) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (752160624964772070827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (752160624964772070827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 752160624964772070827 + (176923250978125000000 : Int) * 1) * (752160624964772070827 : Int) = (929083875942897070827 : Int) * 1 * 752160624964772070827 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G039082P07AtanReduced * ((q11EdgeS003G039082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (929083875942897070827) (752160624964772070827) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1504321249929544141654 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (752160624964772070827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1858167751885794141654 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (929083875942897070827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-44467621052272070827 : Int) * 752160624964772070827 * (1858167751885794141654 : Int) = (-44467621052272070827 : Int) * 1504321249929544141654 * (929083875942897070827 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082P07AtanReduced - ((q11EdgeS003G039082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082P07AtanReduced * ((q11EdgeS003G039082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-44467621052272070827) (1858167751885794141654) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G039082P07AtanRatio = N3.frac (-44467621052272070827) (1858167751885794141654) := rfl
  have hInt35 : (1858167751885794141654 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1858167751885794141654 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-44467621052272070827 : Int) * 1858167751885794141654 = (-44467621052272070827 : Int) * 1858167751885794141654 := rfl
  have hBridge38 : ((q11EdgeS003G039082P07AtanReduced - ((q11EdgeS003G039082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082P07AtanReduced * ((q11EdgeS003G039082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G039082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G039082P07AtanDown_exact : rdn q11EdgeS003G039082P07AtanRatio = q11EdgeS003G039082P07AtanDown := by
  have hBridge1 : q11EdgeS003G039082P07AtanRatio = N3.frac (-44467621052272070827) (1858167751885794141654) := rfl
  have hInt2 : 0 < (1858167751885794141654 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-26312299499 : Int) * 1858167751885794141654 ≤ (-44467621052272070827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 492546920442546740594 rfl
  have hInt4 : (-44467621052272070827 : Int) * 1099511627776 < ((-26312299499 : Int)+1) * 1858167751885794141654 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1365620831443247401059 rfl
  have hBridge5 : (rdn q11EdgeS003G039082P07AtanRatio) = N3.frac (-26312299499) 1099511627776 := root129_rdn_cert (-26312299499 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082P07AtanDown = N3.frac (-26312299499) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-26312299499 : Int) * 1099511627776 = (-26312299499 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G039082P07AtanRatio) = q11EdgeS003G039082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G039082P07AtanUp_exact : rup q11EdgeS003G039082P07AtanRatio = q11EdgeS003G039082P07AtanUp := by
  have hBridge1 : q11EdgeS003G039082P07AtanRatio = N3.frac (-44467621052272070827) (1858167751885794141654) := rfl
  have hInt2 : 0 < (1858167751885794141654 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-26312299498 : Int)-1) * 1858167751885794141654 < (-44467621052272070827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492546920442546740593 rfl
  have hInt4 : (-44467621052272070827 : Int) * 1099511627776 ≤ (-26312299498 : Int) * 1858167751885794141654 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1365620831443247401060 rfl
  have hBridge5 : (rup q11EdgeS003G039082P07AtanRatio) = N3.frac (-26312299498) 1099511627776 := root129_rup_cert (-26312299498 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082P07AtanUp = N3.frac (-13156149749) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-26312299498 : Int) * 549755813888 = (-13156149749 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G039082P07AtanRatio) = q11EdgeS003G039082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G039082P07AtanH0 : Rat := ((8945788373577522731395857706945526501241139667293050624644439208876125385187305355490372838716518001420645698687566173422653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G039082P07AtanH1 : Rat := ((2466217658232128862189329825295233070507241701272934468792455348628595746992582500871840106156388187 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G039082P07AtanH2 : Rat := ((1223924372237690068242354290478491887640830109621630558531261850937305814093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G039082P07AtanH3 : Rat := ((144624244510035771004303080267277043081436980053135 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G039082P07AtanH4 : Rat := ((13291952981816595240908927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G039082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082P07AtanP1 : Rat := ((692337104925075651001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G039082P07AtanP2 : Rat := ((479330666856035211245659042282923952302001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G039082P07AtanP3 : Rat := ((331858406192913331762438040894429712464159566146653447629953001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G039082P07AtanP4 : Rat := ((229757888188651412584461159585192298218330564392290141757194483472268936947108604001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G039082P07AtanP5 : Rat := ((159069911142230152642966668824522528131654459060137155958539052683277800988594893844431866454873388255001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G039082P07AtanP6 : Rat := ((110130001760900657586879271421661003196217728058762505349372153962338162289797173449497527746084084790866499486129677468906001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G039082P07AtanH6_exact : hsum (-q11EdgeS003G039082P07AtanDown ^ 2) 6 0 = q11EdgeS003G039082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G039082P07AtanDown = N3.frac (-26312299499) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26312299499 : Int) * (-26312299499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (692337104925075651001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P07AtanDown ^ 2) = (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) := pow_two q11EdgeS003G039082P07AtanDown
  have hBridge8 : (q11EdgeS003G039082P07AtanDown ^ 2) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P07AtanDown ^ 2)) = N3.frac (-692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G039082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G039082P07AtanH5_exact : hsum (-q11EdgeS003G039082P07AtanDown ^ 2) 5 1 = q11EdgeS003G039082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G039082P07AtanDown = N3.frac (-26312299499) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26312299499 : Int) * (-26312299499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (692337104925075651001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P07AtanDown ^ 2) = (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) := pow_two q11EdgeS003G039082P07AtanDown
  have hBridge8 : (q11EdgeS003G039082P07AtanDown ^ 2) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P07AtanDown ^ 2)) = N3.frac (-692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-692337104925075651001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P07AtanDown ^ 2)) * q11EdgeS003G039082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082P07AtanDown ^ 2)) * q11EdgeS003G039082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082P07AtanDown ^ 2)) * q11EdgeS003G039082P07AtanH6)) = q11EdgeS003G039082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P07AtanDown ^ 2) 5 0 q11EdgeS003G039082P07AtanH6 q11EdgeS003G039082P07AtanH5 q11EdgeS003G039082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d5b7046ad0445248 : q11EdgeS003G039082P07AtanH4 = N3.frac (13291952981816595240908927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G039082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P07AtanH4_exact : hsum (-q11EdgeS003G039082P07AtanDown ^ 2) 4 2 = q11EdgeS003G039082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G039082P07AtanDown = N3.frac (-26312299499) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26312299499 : Int) * (-26312299499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (692337104925075651001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P07AtanDown ^ 2) = (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) := pow_two q11EdgeS003G039082P07AtanDown
  have hBridge8 : (q11EdgeS003G039082P07AtanDown ^ 2) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P07AtanDown ^ 2)) = N3.frac (-692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P07AtanH4 = N3.frac (13291952981816595240908927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d5b7046ad0445248
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-692337104925075651001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-692337104925075651001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P07AtanDown ^ 2)) * q11EdgeS003G039082P07AtanH5) = N3.frac (-692337104925075651001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-692337104925075651001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291952981816595240908927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082P07AtanDown ^ 2)) * q11EdgeS003G039082P07AtanH5)) = N3.frac (13291952981816595240908927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291952981816595240908927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291952981816595240908927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082P07AtanDown ^ 2)) * q11EdgeS003G039082P07AtanH5)) = q11EdgeS003G039082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P07AtanDown ^ 2) 4 1 q11EdgeS003G039082P07AtanH5 q11EdgeS003G039082P07AtanH4 q11EdgeS003G039082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aa20448fcec041dd : q11EdgeS003G039082P07AtanH3 = N3.frac (144624244510035771004303080267277043081436980053135) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G039082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P07AtanH3_exact : hsum (-q11EdgeS003G039082P07AtanDown ^ 2) 3 3 = q11EdgeS003G039082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G039082P07AtanDown = N3.frac (-26312299499) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26312299499 : Int) * (-26312299499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (692337104925075651001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P07AtanDown ^ 2) = (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) := pow_two q11EdgeS003G039082P07AtanDown
  have hBridge8 : (q11EdgeS003G039082P07AtanDown ^ 2) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P07AtanDown ^ 2)) = N3.frac (-692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P07AtanH3 = N3.frac (144624244510035771004303080267277043081436980053135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa20448fcec041dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P07AtanH4 = N3.frac (13291952981816595240908927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d5b7046ad0445248
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-692337104925075651001 : Int) * (13291952981816595240908927 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-9202512246231128265959738804996552071477385927 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P07AtanDown ^ 2)) * q11EdgeS003G039082P07AtanH4) = N3.frac (-9202512246231128265959738804996552071477385927) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-9202512246231128265959738804996552071477385927 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144624244510035771004303080267277043081436980053135 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082P07AtanDown ^ 2)) * q11EdgeS003G039082P07AtanH4)) = N3.frac (144624244510035771004303080267277043081436980053135) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144624244510035771004303080267277043081436980053135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144624244510035771004303080267277043081436980053135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082P07AtanDown ^ 2)) * q11EdgeS003G039082P07AtanH4)) = q11EdgeS003G039082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P07AtanDown ^ 2) 3 2 q11EdgeS003G039082P07AtanH4 q11EdgeS003G039082P07AtanH3 q11EdgeS003G039082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_983ff038812a6bc5 : q11EdgeS003G039082P07AtanH2 = N3.frac (1223924372237690068242354290478491887640830109621630558531261850937305814093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G039082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P07AtanH2_exact : hsum (-q11EdgeS003G039082P07AtanDown ^ 2) 2 4 = q11EdgeS003G039082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G039082P07AtanDown = N3.frac (-26312299499) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26312299499 : Int) * (-26312299499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (692337104925075651001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P07AtanDown ^ 2) = (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) := pow_two q11EdgeS003G039082P07AtanDown
  have hBridge8 : (q11EdgeS003G039082P07AtanDown ^ 2) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P07AtanDown ^ 2)) = N3.frac (-692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P07AtanH2 = N3.frac (1223924372237690068242354290478491887640830109621630558531261850937305814093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_983ff038812a6bc5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P07AtanH3 = N3.frac (144624244510035771004303080267277043081436980053135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa20448fcec041dd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-692337104925075651001 : Int) * (144624244510035771004303080267277043081436980053135 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-100128730746054431774175507270128765523246182634675889402249311695938135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P07AtanDown ^ 2)) * q11EdgeS003G039082P07AtanH3) = N3.frac (-100128730746054431774175507270128765523246182634675889402249311695938135) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-100128730746054431774175507270128765523246182634675889402249311695938135 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223924372237690068242354290478491887640830109621630558531261850937305814093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082P07AtanDown ^ 2)) * q11EdgeS003G039082P07AtanH3)) = N3.frac (1223924372237690068242354290478491887640830109621630558531261850937305814093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223924372237690068242354290478491887640830109621630558531261850937305814093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223924372237690068242354290478491887640830109621630558531261850937305814093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082P07AtanDown ^ 2)) * q11EdgeS003G039082P07AtanH3)) = q11EdgeS003G039082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P07AtanDown ^ 2) 2 3 q11EdgeS003G039082P07AtanH3 q11EdgeS003G039082P07AtanH2 q11EdgeS003G039082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bb79e15fd8e62c85 : q11EdgeS003G039082P07AtanH1 = N3.frac (2466217658232128862189329825295233070507241701272934468792455348628595746992582500871840106156388187) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G039082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P07AtanH1_exact : hsum (-q11EdgeS003G039082P07AtanDown ^ 2) 1 5 = q11EdgeS003G039082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G039082P07AtanDown = N3.frac (-26312299499) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26312299499 : Int) * (-26312299499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (692337104925075651001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P07AtanDown ^ 2) = (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) := pow_two q11EdgeS003G039082P07AtanDown
  have hBridge8 : (q11EdgeS003G039082P07AtanDown ^ 2) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P07AtanDown ^ 2)) = N3.frac (-692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P07AtanH1 = N3.frac (2466217658232128862189329825295233070507241701272934468792455348628595746992582500871840106156388187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb79e15fd8e62c85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P07AtanH2 = N3.frac (1223924372237690068242354290478491887640830109621630558531261850937305814093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_983ff038812a6bc5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-692337104925075651001 : Int) * (1223924372237690068242354290478491887640830109621630558531261850937305814093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-847368256522282976920245330599621858882022048999480496377708406068036284057334404681104255357093 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P07AtanDown ^ 2)) * q11EdgeS003G039082P07AtanH2) = N3.frac (-847368256522282976920245330599621858882022048999480496377708406068036284057334404681104255357093) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-847368256522282976920245330599621858882022048999480496377708406068036284057334404681104255357093 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466217658232128862189329825295233070507241701272934468792455348628595746992582500871840106156388187 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082P07AtanDown ^ 2)) * q11EdgeS003G039082P07AtanH2)) = N3.frac (2466217658232128862189329825295233070507241701272934468792455348628595746992582500871840106156388187) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466217658232128862189329825295233070507241701272934468792455348628595746992582500871840106156388187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466217658232128862189329825295233070507241701272934468792455348628595746992582500871840106156388187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082P07AtanDown ^ 2)) * q11EdgeS003G039082P07AtanH2)) = q11EdgeS003G039082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P07AtanDown ^ 2) 1 4 q11EdgeS003G039082P07AtanH2 q11EdgeS003G039082P07AtanH1 q11EdgeS003G039082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7a2cdb823c541914 : q11EdgeS003G039082P07AtanH0 = N3.frac (8945788373577522731395857706945526501241139667293050624644439208876125385187305355490372838716518001420645698687566173422653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G039082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P07AtanH0_exact : hsum (-q11EdgeS003G039082P07AtanDown ^ 2) 0 6 = q11EdgeS003G039082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G039082P07AtanDown = N3.frac (-26312299499) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26312299499 : Int) * (-26312299499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (692337104925075651001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P07AtanDown ^ 2) = (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) := pow_two q11EdgeS003G039082P07AtanDown
  have hBridge8 : (q11EdgeS003G039082P07AtanDown ^ 2) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P07AtanDown ^ 2)) = N3.frac (-692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P07AtanH0 = N3.frac (8945788373577522731395857706945526501241139667293050624644439208876125385187305355490372838716518001420645698687566173422653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a2cdb823c541914
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P07AtanH1 = N3.frac (2466217658232128862189329825295233070507241701272934468792455348628595746992582500871840106156388187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb79e15fd8e62c85
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-692337104925075651001 : Int) * (2466217658232128862189329825295233070507241701272934468792455348628595746992582500871840106156388187 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1707453993615531761902224044909643311290904860208847313795461537218625101049383901348310399159584504758792198003891125187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P07AtanDown ^ 2)) * q11EdgeS003G039082P07AtanH1) = N3.frac (-1707453993615531761902224044909643311290904860208847313795461537218625101049383901348310399159584504758792198003891125187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1707453993615531761902224044909643311290904860208847313795461537218625101049383901348310399159584504758792198003891125187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945788373577522731395857706945526501241139667293050624644439208876125385187305355490372838716518001420645698687566173422653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082P07AtanDown ^ 2)) * q11EdgeS003G039082P07AtanH1)) = N3.frac (8945788373577522731395857706945526501241139667293050624644439208876125385187305355490372838716518001420645698687566173422653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945788373577522731395857706945526501241139667293050624644439208876125385187305355490372838716518001420645698687566173422653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945788373577522731395857706945526501241139667293050624644439208876125385187305355490372838716518001420645698687566173422653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082P07AtanDown ^ 2)) * q11EdgeS003G039082P07AtanH1)) = q11EdgeS003G039082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P07AtanDown ^ 2) 0 5 q11EdgeS003G039082P07AtanH1 q11EdgeS003G039082P07AtanH0 q11EdgeS003G039082P07AtanH1_exact hBridge33
theorem q11EdgeS003G039082P07AtanP0_exact : (q11EdgeS003G039082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G039082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G039082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_16f3c1a5cb8c2470 : q11EdgeS003G039082P07AtanP1 = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G039082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P07AtanP1_exact : (q11EdgeS003G039082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G039082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G039082P07AtanP1 = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16f3c1a5cb8c2470
  have hBridge2 : q11EdgeS003G039082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082P07AtanDown = N3.frac (-26312299499) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26312299499 : Int) * (-26312299499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (692337104925075651001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P07AtanDown ^ 2) = (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) := pow_two q11EdgeS003G039082P07AtanDown
  have hBridge10 : (q11EdgeS003G039082P07AtanDown ^ 2) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (692337104925075651001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (692337104925075651001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P07AtanP0 * (q11EdgeS003G039082P07AtanDown ^ 2)) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (692337104925075651001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (692337104925075651001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P07AtanP0 * (q11EdgeS003G039082P07AtanDown ^ 2)) = q11EdgeS003G039082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P07AtanDown ^ 2) 0 q11EdgeS003G039082P07AtanP0 q11EdgeS003G039082P07AtanP1 q11EdgeS003G039082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_262db9be575bed9c : q11EdgeS003G039082P07AtanP2 = N3.frac (479330666856035211245659042282923952302001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G039082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P07AtanP2_exact : (q11EdgeS003G039082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G039082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G039082P07AtanP2 = N3.frac (479330666856035211245659042282923952302001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_262db9be575bed9c
  have hBridge2 : q11EdgeS003G039082P07AtanP1 = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16f3c1a5cb8c2470
  have hBridge3 : q11EdgeS003G039082P07AtanDown = N3.frac (-26312299499) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26312299499 : Int) * (-26312299499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (692337104925075651001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P07AtanDown ^ 2) = (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) := pow_two q11EdgeS003G039082P07AtanDown
  have hBridge10 : (q11EdgeS003G039082P07AtanDown ^ 2) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (692337104925075651001 : Int) * (692337104925075651001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (479330666856035211245659042282923952302001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P07AtanP1 * (q11EdgeS003G039082P07AtanDown ^ 2)) = N3.frac (479330666856035211245659042282923952302001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (479330666856035211245659042282923952302001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (479330666856035211245659042282923952302001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P07AtanP1 * (q11EdgeS003G039082P07AtanDown ^ 2)) = q11EdgeS003G039082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P07AtanDown ^ 2) 1 q11EdgeS003G039082P07AtanP1 q11EdgeS003G039082P07AtanP2 q11EdgeS003G039082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c53b911944125686 : q11EdgeS003G039082P07AtanP3 = N3.frac (331858406192913331762438040894429712464159566146653447629953001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G039082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P07AtanP3_exact : (q11EdgeS003G039082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G039082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G039082P07AtanP3 = N3.frac (331858406192913331762438040894429712464159566146653447629953001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c53b911944125686
  have hBridge2 : q11EdgeS003G039082P07AtanP2 = N3.frac (479330666856035211245659042282923952302001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_262db9be575bed9c
  have hBridge3 : q11EdgeS003G039082P07AtanDown = N3.frac (-26312299499) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26312299499 : Int) * (-26312299499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (692337104925075651001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P07AtanDown ^ 2) = (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) := pow_two q11EdgeS003G039082P07AtanDown
  have hBridge10 : (q11EdgeS003G039082P07AtanDown ^ 2) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (479330666856035211245659042282923952302001 : Int) * (692337104925075651001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (331858406192913331762438040894429712464159566146653447629953001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P07AtanP2 * (q11EdgeS003G039082P07AtanDown ^ 2)) = N3.frac (331858406192913331762438040894429712464159566146653447629953001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (331858406192913331762438040894429712464159566146653447629953001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (331858406192913331762438040894429712464159566146653447629953001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P07AtanP2 * (q11EdgeS003G039082P07AtanDown ^ 2)) = q11EdgeS003G039082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P07AtanDown ^ 2) 2 q11EdgeS003G039082P07AtanP2 q11EdgeS003G039082P07AtanP3 q11EdgeS003G039082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_894eb523d6f9a7dd : q11EdgeS003G039082P07AtanP4 = N3.frac (229757888188651412584461159585192298218330564392290141757194483472268936947108604001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G039082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P07AtanP4_exact : (q11EdgeS003G039082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G039082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G039082P07AtanP4 = N3.frac (229757888188651412584461159585192298218330564392290141757194483472268936947108604001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_894eb523d6f9a7dd
  have hBridge2 : q11EdgeS003G039082P07AtanP3 = N3.frac (331858406192913331762438040894429712464159566146653447629953001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c53b911944125686
  have hBridge3 : q11EdgeS003G039082P07AtanDown = N3.frac (-26312299499) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26312299499 : Int) * (-26312299499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (692337104925075651001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P07AtanDown ^ 2) = (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) := pow_two q11EdgeS003G039082P07AtanDown
  have hBridge10 : (q11EdgeS003G039082P07AtanDown ^ 2) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (331858406192913331762438040894429712464159566146653447629953001 : Int) * (692337104925075651001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (229757888188651412584461159585192298218330564392290141757194483472268936947108604001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P07AtanP3 * (q11EdgeS003G039082P07AtanDown ^ 2)) = N3.frac (229757888188651412584461159585192298218330564392290141757194483472268936947108604001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (229757888188651412584461159585192298218330564392290141757194483472268936947108604001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (229757888188651412584461159585192298218330564392290141757194483472268936947108604001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P07AtanP3 * (q11EdgeS003G039082P07AtanDown ^ 2)) = q11EdgeS003G039082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P07AtanDown ^ 2) 3 q11EdgeS003G039082P07AtanP3 q11EdgeS003G039082P07AtanP4 q11EdgeS003G039082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_35dfb08dcdf44362 : q11EdgeS003G039082P07AtanP5 = N3.frac (159069911142230152642966668824522528131654459060137155958539052683277800988594893844431866454873388255001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G039082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P07AtanP5_exact : (q11EdgeS003G039082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G039082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G039082P07AtanP5 = N3.frac (159069911142230152642966668824522528131654459060137155958539052683277800988594893844431866454873388255001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_35dfb08dcdf44362
  have hBridge2 : q11EdgeS003G039082P07AtanP4 = N3.frac (229757888188651412584461159585192298218330564392290141757194483472268936947108604001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_894eb523d6f9a7dd
  have hBridge3 : q11EdgeS003G039082P07AtanDown = N3.frac (-26312299499) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26312299499 : Int) * (-26312299499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (692337104925075651001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P07AtanDown ^ 2) = (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) := pow_two q11EdgeS003G039082P07AtanDown
  have hBridge10 : (q11EdgeS003G039082P07AtanDown ^ 2) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (229757888188651412584461159585192298218330564392290141757194483472268936947108604001 : Int) * (692337104925075651001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (159069911142230152642966668824522528131654459060137155958539052683277800988594893844431866454873388255001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P07AtanP4 * (q11EdgeS003G039082P07AtanDown ^ 2)) = N3.frac (159069911142230152642966668824522528131654459060137155958539052683277800988594893844431866454873388255001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (159069911142230152642966668824522528131654459060137155958539052683277800988594893844431866454873388255001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (159069911142230152642966668824522528131654459060137155958539052683277800988594893844431866454873388255001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P07AtanP4 * (q11EdgeS003G039082P07AtanDown ^ 2)) = q11EdgeS003G039082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P07AtanDown ^ 2) 4 q11EdgeS003G039082P07AtanP4 q11EdgeS003G039082P07AtanP5 q11EdgeS003G039082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e9f33e480d60eaae : q11EdgeS003G039082P07AtanP6 = N3.frac (110130001760900657586879271421661003196217728058762505349372153962338162289797173449497527746084084790866499486129677468906001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G039082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P07AtanP6_exact : (q11EdgeS003G039082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G039082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G039082P07AtanP6 = N3.frac (110130001760900657586879271421661003196217728058762505349372153962338162289797173449497527746084084790866499486129677468906001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e9f33e480d60eaae
  have hBridge2 : q11EdgeS003G039082P07AtanP5 = N3.frac (159069911142230152642966668824522528131654459060137155958539052683277800988594893844431866454873388255001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_35dfb08dcdf44362
  have hBridge3 : q11EdgeS003G039082P07AtanDown = N3.frac (-26312299499) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26312299499 : Int) * (-26312299499 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (692337104925075651001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P07AtanDown ^ 2) = (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanDown) := pow_two q11EdgeS003G039082P07AtanDown
  have hBridge10 : (q11EdgeS003G039082P07AtanDown ^ 2) = N3.frac (692337104925075651001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (159069911142230152642966668824522528131654459060137155958539052683277800988594893844431866454873388255001 : Int) * (692337104925075651001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (110130001760900657586879271421661003196217728058762505349372153962338162289797173449497527746084084790866499486129677468906001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P07AtanP5 * (q11EdgeS003G039082P07AtanDown ^ 2)) = N3.frac (110130001760900657586879271421661003196217728058762505349372153962338162289797173449497527746084084790866499486129677468906001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110130001760900657586879271421661003196217728058762505349372153962338162289797173449497527746084084790866499486129677468906001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (110130001760900657586879271421661003196217728058762505349372153962338162289797173449497527746084084790866499486129677468906001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P07AtanP5 * (q11EdgeS003G039082P07AtanDown ^ 2)) = q11EdgeS003G039082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P07AtanDown ^ 2) 5 q11EdgeS003G039082P07AtanP5 q11EdgeS003G039082P07AtanP6 q11EdgeS003G039082P07AtanP5_exact hBridge19
def q11EdgeS003G039082P07AtanSeries : QI := ⟨((-3699307468992456247796533286950150400299908315922216526355378287984701395834629780827443914097180198341177273515646957266214106809290431872477324083367782377971 : Rat) / (45045 * 2 ^ 520)), ((-3699307468851837084327467845907769919735319882643127448102251260020110890847699521507899847381930182670498146460025416990110035989525896275498883451486514451981 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G039082P07AtanShifted : QI := ⟨((6483684975657590220587484446704524904807330890545097435837334931730572219317721657377280207757907946300390832954655741964674093875989349306850292769161290304706131066927257213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1296736995134200141812345481075651382516914105470057690540213985791306172475872232601918033110864344617908394949436762682992577621348824360082970552707015561327630223246189031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G039082P07AtanPositive : QI := ⟨((3335537600557899244182248244497428308868972457316327621037342479543217258361068097919803156429113125679426970250133856199053265470597594721337783843015973267369353723183013401 : Rat) / (859165191650390625 * 2 ^ 520)), ((16677688002802906709459209121127214407389473988333628723956246715424049861588117425069270913371503687848644443697607528824985966927005717799558574870008357603822380427850475907 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G039082P07AtanValue : QI := ⟨((1243630167203 : Rat) / 1099511627776), ((1243630167205 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d194591c2bc8011f : q11EdgeS003G039082P07AtanSeries.lo = N3.frac (-3699307468992456247796533286950150400299908315922216526355378287984701395834629780827443914097180198341177273515646957266214106809290431872477324083367782377971) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f63b9a6e4e701e9 : q11EdgeS003G039082P07AtanSeries.hi = N3.frac (-3699307468851837084327467845907769919735319882643127448102251260020110890847699521507899847381930182670498146460025416990110035989525896275498883451486514451981) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P07AtanSeries_exact : atser q11EdgeS003G039082P07AtanRatio = q11EdgeS003G039082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G039082P07AtanRatio q11EdgeS003G039082P07AtanDown q11EdgeS003G039082P07AtanUp q11EdgeS003G039082P07AtanH0 q11EdgeS003G039082P07AtanP6 q11EdgeS003G039082P07AtanSeries
    q11EdgeS003G039082P07AtanDown_exact q11EdgeS003G039082P07AtanUp_exact q11EdgeS003G039082P07AtanH0_exact q11EdgeS003G039082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P07AtanDown = N3.frac (-26312299499) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G039082P07AtanUp = N3.frac (-13156149749) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G039082P07AtanH0 = N3.frac (8945788373577522731395857706945526501241139667293050624644439208876125385187305355490372838716518001420645698687566173422653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a2cdb823c541914
  have hBridge7 : q11EdgeS003G039082P07AtanP6 = N3.frac (110130001760900657586879271421661003196217728058762505349372153962338162289797173449497527746084084790866499486129677468906001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e9f33e480d60eaae
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-26312299499 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26312299498 rfl
  have hBridge11 : q11EdgeS003G039082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-26312299499 : Int) * (8945788373577522731395857706945526501241139667293050624644439208876125385187305355490372838716518001420645698687566173422653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-235384262940243876202968338313138065778898462145903962637013514848847230325725116726429354143483844411804937105833352382478219647150847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanH0) = N3.frac (-235384262940243876202968338313138065778898462145903962637013514848847230325725116726429354143483844411804937105833352382478219647150847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G039082P07AtanDown) = N3.frac (26312299499) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-26312299499) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (26312299499 : Int) * (110130001760900657586879271421661003196217728058762505349372153962338162289797173449497527746084084790866499486129677468906001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2897773590158215490412014002401655832147677124695494912064269746667781292486410859766829901115026863454590114204773669914126958190393499 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G039082P07AtanDown) * q11EdgeS003G039082P07AtanP6) = N3.frac (2897773590158215490412014002401655832147677124695494912064269746667781292486410859766829901115026863454590114204773669914126958190393499) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2897773590158215490412014002401655832147677124695494912064269746667781292486410859766829901115026863454590114204773669914126958190393499 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2897773590158215490412014002401655832147677124695494912064269746667781292486410859766829901115026863454590114204773669914126958190393499 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G039082P07AtanDown) * q11EdgeS003G039082P07AtanP6) / (13 : Rat)) = N3.frac (2897773590158215490412014002401655832147677124695494912064269746667781292486410859766829901115026863454590114204773669914126958190393499) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-235384262940243876202968338313138065778898462145903962637013514848847230325725116726429354143483844411804937105833352382478219647150847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2897773590158215490412014002401655832147677124695494912064269746667781292486410859766829901115026863454590114204773669914126958190393499 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3699307468992456247796533286950150400299908315922216526355378287984701395834629780827443914097180198341177273515646957266214106809290431872477324083367782377971 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanH0) - (((-q11EdgeS003G039082P07AtanDown) * q11EdgeS003G039082P07AtanP6) / (13 : Rat))) = N3.frac (-3699307468992456247796533286950150400299908315922216526355378287984701395834629780827443914097180198341177273515646957266214106809290431872477324083367782377971) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-235384262940243876202968338313138065778898462145903962637013514848847230325725116726429354143483844411804937105833352382478219647150847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2897773590158215490412014002401655832147677124695494912064269746667781292486410859766829901115026863454590114204773669914126958190393499 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3699307468992456247776451715970353966951353058885573051438594885510561616094024391483036189740249371082993142300919821102473797317851350339972424263108355429901 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanH0) + (((-q11EdgeS003G039082P07AtanDown) * q11EdgeS003G039082P07AtanP6) / (13 : Rat))) = N3.frac (-3699307468992456247776451715970353966951353058885573051438594885510561616094024391483036189740249371082993142300919821102473797317851350339972424263108355429901) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-13156149749 : Int) * 1099511627776 - (-26312299499 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G039082P07AtanUp - q11EdgeS003G039082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-3699307468992456247776451715970353966951353058885573051438594885510561616094024391483036189740249371082993142300919821102473797317851350339972424263108355429901 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3699307468851837084327467845907769919735319882643127448102251260020110890847699521507899847381930182670498146460025416990110035989525896275498883451486514451981 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanH0) + (((-q11EdgeS003G039082P07AtanDown) * q11EdgeS003G039082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G039082P07AtanUp - q11EdgeS003G039082P07AtanDown)) = N3.frac (-3699307468851837084327467845907769919735319882643127448102251260020110890847699521507899847381930182670498146460025416990110035989525896275498883451486514451981) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G039082P07AtanSeries.lo = N3.frac (-3699307468992456247796533286950150400299908315922216526355378287984701395834629780827443914097180198341177273515646957266214106809290431872477324083367782377971) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d194591c2bc8011f
  have hBridge53 : q11EdgeS003G039082P07AtanSeries.hi = N3.frac (-3699307468851837084327467845907769919735319882643127448102251260020110890847699521507899847381930182670498146460025416990110035989525896275498883451486514451981) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f63b9a6e4e701e9
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-3699307468992456247796533286950150400299908315922216526355378287984701395834629780827443914097180198341177273515646957266214106809290431872477324083367782377971 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-3699307468992456247796533286950150400299908315922216526355378287984701395834629780827443914097180198341177273515646957266214106809290431872477324083367782377971 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanH0) - (((-q11EdgeS003G039082P07AtanDown) * q11EdgeS003G039082P07AtanP6) / (13 : Rat))) = q11EdgeS003G039082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-3699307468851837084327467845907769919735319882643127448102251260020110890847699521507899847381930182670498146460025416990110035989525896275498883451486514451981 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-3699307468851837084327467845907769919735319882643127448102251260020110890847699521507899847381930182670498146460025416990110035989525896275498883451486514451981 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G039082P07AtanDown * q11EdgeS003G039082P07AtanH0) + (((-q11EdgeS003G039082P07AtanDown) * q11EdgeS003G039082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G039082P07AtanUp - q11EdgeS003G039082P07AtanDown)) = q11EdgeS003G039082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_758780586413a732 : q11EdgeS003G039082P07AtanShifted.lo = N3.frac (6483684975657590220587484446704524904807330890545097435837334931730572219317721657377280207757907946300390832954655741964674093875989349306850292769161290304706131066927257213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e3a44c7adfd0549 : q11EdgeS003G039082P07AtanShifted.hi = N3.frac (1296736995134200141812345481075651382516914105470057690540213985791306172475872232601918033110864344617908394949436762682992577621348824360082970552707015561327630223246189031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P07AtanShifted_exact : atanS q11EdgeS003G039082P07AtanReduced = q11EdgeS003G039082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G039082P07AtanReduced q11EdgeS003G039082P07AtanRatio q11EdgeS003G039082P07AtanIndex q11EdgeS003G039082P07AtanSeries q11EdgeS003G039082P07AtanShifted
    q11EdgeS003G039082P07AtanIndex_exact q11EdgeS003G039082P07AtanRatio_exact q11EdgeS003G039082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G039082P07AtanSeries.lo = N3.frac (-3699307468992456247796533286950150400299908315922216526355378287984701395834629780827443914097180198341177273515646957266214106809290431872477324083367782377971) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d194591c2bc8011f
  have hBridge9 : q11EdgeS003G039082P07AtanSeries.hi = N3.frac (-3699307468851837084327467845907769919735319882643127448102251260020110890847699521507899847381930182670498146460025416990110035989525896275498883451486514451981) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f63b9a6e4e701e9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-3699307468992456247796533286950150400299908315922216526355378287984701395834629780827443914097180198341177273515646957266214106809290431872477324083367782377971 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6483684975657590220587484446704524904807330890545097435837334931730572219317721657377280207757907946300390832954655741964674093875989349306850292769161290304706131066927257213 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G039082P07AtanSeries.lo) = N3.frac (6483684975657590220587484446704524904807330890545097435837334931730572219317721657377280207757907946300390832954655741964674093875989349306850292769161290304706131066927257213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-3699307468851837084327467845907769919735319882643127448102251260020110890847699521507899847381930182670498146460025416990110035989525896275498883451486514451981 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1296736995134200141812345481075651382516914105470057690540213985791306172475872232601918033110864344617908394949436762682992577621348824360082970552707015561327630223246189031 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G039082P07AtanSeries.hi) = N3.frac (1296736995134200141812345481075651382516914105470057690540213985791306172475872232601918033110864344617908394949436762682992577621348824360082970552707015561327630223246189031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G039082P07AtanShifted.lo = N3.frac (6483684975657590220587484446704524904807330890545097435837334931730572219317721657377280207757907946300390832954655741964674093875989349306850292769161290304706131066927257213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_758780586413a732
  have hBridge21 : q11EdgeS003G039082P07AtanShifted.hi = N3.frac (1296736995134200141812345481075651382516914105470057690540213985791306172475872232601918033110864344617908394949436762682992577621348824360082970552707015561327630223246189031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e3a44c7adfd0549
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6483684975657590220587484446704524904807330890545097435837334931730572219317721657377280207757907946300390832954655741964674093875989349306850292769161290304706131066927257213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6483684975657590220587484446704524904807330890545097435837334931730572219317721657377280207757907946300390832954655741964674093875989349306850292769161290304706131066927257213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G039082P07AtanSeries.lo) = q11EdgeS003G039082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1296736995134200141812345481075651382516914105470057690540213985791306172475872232601918033110864344617908394949436762682992577621348824360082970552707015561327630223246189031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1296736995134200141812345481075651382516914105470057690540213985791306172475872232601918033110864344617908394949436762682992577621348824360082970552707015561327630223246189031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G039082P07AtanSeries.hi) = q11EdgeS003G039082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G039082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_857407921fbd0dbf : q11EdgeS003G039082P07AtanPositive.lo = N3.frac (3335537600557899244182248244497428308868972457316327621037342479543217258361068097919803156429113125679426970250133856199053265470597594721337783843015973267369353723183013401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b4b671df01e5027e : q11EdgeS003G039082P07AtanPositive.hi = N3.frac (16677688002802906709459209121127214407389473988333628723956246715424049861588117425069270913371503687848644443697607528824985966927005717799558574870008357603822380427850475907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P07AtanPositive_exact : atanP q11EdgeS003G039082P07AtanMagnitude = q11EdgeS003G039082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G039082P07AtanMagnitude q11EdgeS003G039082P07AtanReduced q11EdgeS003G039082P07AtanShifted q11EdgeS003G039082P07AtanPositive
    q11EdgeS003G039082P07AtanReduced_exact q11EdgeS003G039082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P07AtanMagnitude = N3.frac (752160624964772070827) (353846501956250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (353846501956250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353846501956249999999 rfl
  have hInt7 : (1 : Int) * 353846501956250000000 < (752160624964772070827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398314123008522070826 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G039082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G039082P07AtanShifted.lo = N3.frac (6483684975657590220587484446704524904807330890545097435837334931730572219317721657377280207757907946300390832954655741964674093875989349306850292769161290304706131066927257213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_758780586413a732
  have hBridge24 : q11EdgeS003G039082P07AtanShifted.hi = N3.frac (1296736995134200141812345481075651382516914105470057690540213985791306172475872232601918033110864344617908394949436762682992577621348824360082970552707015561327630223246189031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e3a44c7adfd0549
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1296736995134200141812345481075651382516914105470057690540213985791306172475872232601918033110864344617908394949436762682992577621348824360082970552707015561327630223246189031 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3335537600557899244182248244497428308868972457316327621037342479543217258361068097919803156429113125679426970250133856199053265470597594721337783843015973267369353723183013401 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082P07AtanShifted.hi) = N3.frac (3335537600557899244182248244497428308868972457316327621037342479543217258361068097919803156429113125679426970250133856199053265470597594721337783843015973267369353723183013401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6483684975657590220587484446704524904807330890545097435837334931730572219317721657377280207757907946300390832954655741964674093875989349306850292769161290304706131066927257213 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16677688002802906709459209121127214407389473988333628723956246715424049861588117425069270913371503687848644443697607528824985966927005717799558574870008357603822380427850475907 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082P07AtanShifted.lo) = N3.frac (16677688002802906709459209121127214407389473988333628723956246715424049861588117425069270913371503687848644443697607528824985966927005717799558574870008357603822380427850475907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G039082P07AtanPositive.lo = N3.frac (3335537600557899244182248244497428308868972457316327621037342479543217258361068097919803156429113125679426970250133856199053265470597594721337783843015973267369353723183013401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_857407921fbd0dbf
  have hBridge46 : q11EdgeS003G039082P07AtanPositive.hi = N3.frac (16677688002802906709459209121127214407389473988333628723956246715424049861588117425069270913371503687848644443697607528824985966927005717799558574870008357603822380427850475907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4b671df01e5027e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3335537600557899244182248244497428308868972457316327621037342479543217258361068097919803156429113125679426970250133856199053265470597594721337783843015973267369353723183013401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3335537600557899244182248244497428308868972457316327621037342479543217258361068097919803156429113125679426970250133856199053265470597594721337783843015973267369353723183013401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082P07AtanShifted.hi) = q11EdgeS003G039082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16677688002802906709459209121127214407389473988333628723956246715424049861588117425069270913371503687848644443697607528824985966927005717799558574870008357603822380427850475907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16677688002802906709459209121127214407389473988333628723956246715424049861588117425069270913371503687848644443697607528824985966927005717799558574870008357603822380427850475907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082P07AtanShifted.lo) = q11EdgeS003G039082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G039082P07AtanValue_exact : atanI q11EdgeS003G039082P07AtanArgument = q11EdgeS003G039082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G039082P07AtanArgument q11EdgeS003G039082P07AtanMagnitude q11EdgeS003G039082P07AtanPositive q11EdgeS003G039082P07AtanValue
    q11EdgeS003G039082P07AtanMagnitude_exact q11EdgeS003G039082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P07AtanArgument = N3.frac (752160624964772070827) (353846501956250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (353846501956250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353846501956249999999 rfl
  have hInt7 : (0 : Int) * 353846501956250000000 ≤ (752160624964772070827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 752160624964772070827 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G039082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082P07AtanPositive.lo = N3.frac (3335537600557899244182248244497428308868972457316327621037342479543217258361068097919803156429113125679426970250133856199053265470597594721337783843015973267369353723183013401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_857407921fbd0dbf
  have hBridge10 : q11EdgeS003G039082P07AtanPositive.hi = N3.frac (16677688002802906709459209121127214407389473988333628723956246715424049861588117425069270913371503687848644443697607528824985966927005717799558574870008357603822380427850475907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4b671df01e5027e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1243630167203 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3335537600557899244182248244497428308868972457316327621037342479543217258361068097919803156429113125679426970250133856199053265470597594721337783843015973267369353723183013401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2604482575746089302695266216664948588403280314161914415537299636349266924287968764310835567981879445930065151090837977882777037556625819752500624516592382394081172486331826176 rfl
  have hInt13 : (3335537600557899244182248244497428308868972457316327621037342479543217258361068097919803156429113125679426970250133856199053265470597594721337783843015973267369353723183013401 : Int) * 1099511627776 < ((1243630167203 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 344515022907544907999616381207035487828692505118282653308197557168540012893002542183502458194527609247168662639680890089426788865562330849243045988676456005918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS003G039082P07AtanPositive.lo) = N3.frac (1243630167203) 1099511627776 := root129_rdn_cert (1243630167203 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1243630167205 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16677688002802906709459209121127214407389473988333628723956246715424049861588117425069270913371503687848644443697607528824985966927005717799558574870008357603822380427850475907 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13022412978109866350742608483390550060045173765980722594035578224126134983944118653330129889107335685575584465409935727297143209481874727500813559888773255805000089241839992831 rfl
  have hInt17 : (16677688002802906709459209121127214407389473988333628723956246715424049861588117425069270913371503687848644443697607528824985966927005717799558574870008357603822380427850475907 : Int) * 1099511627776 ≤ (1243630167205 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1722575015158304702731804505969370321114690330420262750191907743462899701960737879141560241774699590310584603242658612563875922629066025507904792637570936194999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS003G039082P07AtanPositive.hi) = N3.frac (1243630167205) 1099511627776 := root129_rup_cert (1243630167205 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G039082P07AtanValue.lo = N3.frac (1243630167203) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G039082P07AtanValue.hi = N3.frac (1243630167205) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1243630167203 : Int) * 1099511627776 = (1243630167203 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G039082P07AtanPositive.lo) = q11EdgeS003G039082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1243630167205 : Int) * 1099511627776 = (1243630167205 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G039082P07AtanPositive.hi) = q11EdgeS003G039082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G039082P07 : EV := ⟨⟨((-75462614303 : Rat) / 274877906944), ((-150925228603 : Rat) / 549755813888)⟩, ⟨((496616091279 : Rat) / 2199023255552), ((248308045643 : Rat) / 1099511627776)⟩, ⟨((1243630167203 : Rat) / 1099511627776), ((1243630167205 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G039082P07AtU_exact : edge q11EdgeS003G039082P07U q11EdgeS003G039082Y = q11EdgeS003G039082P07 := by
  refine q11Edge082_exact q11EdgeS003G039082P07U q11EdgeS003G039082Y q11EdgeS003G039082P07LogArgument q11EdgeS003G039082P07AtanArgument q11EdgeS003G039082P07LogValue q11EdgeS003G039082P07AtanValue q11EdgeS003G039082P07
    q11EdgeS003G039082P07LogArgument_exact q11EdgeS003G039082P07AtanArgument_exact q11EdgeS003G039082P07LogValue_exact q11EdgeS003G039082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P07U = N3.frac (752160624964772070827) (663201360598516255625) := rfl
  have hBridge5 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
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
  have hInt17 : 0 < (663201360598516255625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663201360598516255624 rfl
  have hInt18 : (0 : Int) * 663201360598516255625 ≤ (752160624964772070827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 752160624964772070827 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G039082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1061122176957626009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061122176957626008 rfl
  have hInt22 : (0 : Int) * 1061122176957626009 ≤ (566154403130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566154403130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G039082P07LogValue.lo = N3.frac (496616091279) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G039082P07LogValue.hi = N3.frac (248308045643) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (496616091279 : Int) * (2199023255552 : Int) = (496616091279 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P07LogValue.lo) = N3.frac (496616091279) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (248308045643 : Int) * (1099511627776 : Int) = (248308045643 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P07LogValue.hi) = N3.frac (248308045643) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G039082P07AtanValue.lo = N3.frac (1243630167203) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G039082P07AtanValue.hi = N3.frac (1243630167205) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((496616091279 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1702407164273 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1702407164273) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (663201360598516255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1458395215069865115665280532480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (752160624964772070827 : Int) * (-1702407164273 : Int) * (1458395215069865115665280532480000 : Int) = (-1280483636624085071618382979963771 : Int) * 663201360598516255625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1280483636624085071618382979963771) (1458395215069865115665280532480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (566154403130000000 : Int) * (1243630167203 : Int) * (9114970094186656972908003328 : Int) = (5500677304900598176135859375 : Int) * 1061122176957626009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G039082Y * q11EdgeS003G039082P07AtanValue.lo) = N3.frac (5500677304900598176135859375) (9114970094186656972908003328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1458395215069865115665280532480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1458395215069865115665280532480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1280483636624085071618382979963771 : Int) * 9114970094186656972908003328 + (5500677304900598176135859375 : Int) * 1458395215069865115665280532480000) * (1458395215069865115665280532480000 : Int) = (-400375267839989363436645479963771 : Int) * 1458395215069865115665280532480000 * 9114970094186656972908003328 := rfl
  have hBridge57 : ((q11EdgeS003G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P07AtanValue.lo)) = N3.frac (-400375267839989363436645479963771) (1458395215069865115665280532480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((248308045643 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-851203582133 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P07LogValue.hi) - (1 : Rat)) = N3.frac (-851203582133) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (663201360598516255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (729197607534932557832640266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (752160624964772070827 : Int) * (-851203582133 : Int) * (729197607534932557832640266240000 : Int) = (-640241818309409973621814787733991 : Int) * 663201360598516255625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P07LogValue.hi) - (1 : Rat))) = N3.frac (-640241818309409973621814787733991) (729197607534932557832640266240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (566154403130000000 : Int) * (1243630167205 : Int) * (9114970094186656972908003328 : Int) = (5500677304909444338684765625 : Int) * 1061122176957626009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G039082Y * q11EdgeS003G039082P07AtanValue.hi) = N3.frac (5500677304909444338684765625) (9114970094186656972908003328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (729197607534932557832640266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (729197607534932557832640266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-640241818309409973621814787733991 : Int) * 9114970094186656972908003328 + (5500677304909444338684765625 : Int) * 729197607534932557832640266240000) * (729197607534932557832640266240000 : Int) = (-200187633916654426527033537733991 : Int) * 729197607534932557832640266240000 * 9114970094186656972908003328 := rfl
  have hBridge77 : ((q11EdgeS003G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P07AtanValue.hi)) = N3.frac (-200187633916654426527033537733991) (729197607534932557832640266240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1458395215069865115665280532480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-301850457212 : Int) * 1458395215069865115665280532480000 ≤ (-400375267839989363436645479963771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 633169187982063159332170528456704 rfl
  have hInt80 : (-400375267839989363436645479963771 : Int) * 1099511627776 < ((-301850457212 : Int)+1) * 1458395215069865115665280532480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825226027087801956333110004023295 rfl
  have hBridge81 : (rdn ((q11EdgeS003G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P07AtanValue.lo))) = N3.frac (-301850457212) 1099511627776 := root129_rdn_cert (-301850457212 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (729197607534932557832640266240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-301850457206 : Int)-1) * 729197607534932557832640266240000 < (-200187633916654426527033537733991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343245978877993810057843896745983 rfl
  have hInt84 : (-200187633916654426527033537733991 : Int) * 1099511627776 ≤ (-301850457206 : Int) * 729197607534932557832640266240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 385951628656938747774796369494016 rfl
  have hBridge85 : (rup ((q11EdgeS003G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P07AtanValue.hi))) = N3.frac (-301850457206) 1099511627776 := root129_rup_cert (-301850457206 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G039082P07.g.lo = N3.frac (-75462614303) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-301850457212 : Int) * 274877906944 = (-75462614303 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P07AtanValue.lo))) = q11EdgeS003G039082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G039082P07.g.hi = N3.frac (-150925228603) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-301850457206 : Int) * 549755813888 = (-150925228603 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P07AtanValue.hi))) = q11EdgeS003G039082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G039082P07.l.lo = N3.frac (496616091279) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (496616091279 : Int) * 2199023255552 = (496616091279 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P07LogValue.lo) = q11EdgeS003G039082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G039082P07.l.hi = N3.frac (248308045643) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (248308045643 : Int) * 1099511627776 = (248308045643 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P07LogValue.hi) = q11EdgeS003G039082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G039082P07.a.lo = N3.frac (1243630167203) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1243630167203 : Int) * 1099511627776 = (1243630167203 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G039082P07AtanValue.lo = q11EdgeS003G039082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G039082P07.a.hi = N3.frac (1243630167205) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1243630167205 : Int) * 1099511627776 = (1243630167205 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G039082P07AtanValue.hi = q11EdgeS003G039082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G039082P07_exact : edge (q11EdgeS003G039082X - pinnedEdge 7) q11EdgeS003G039082Y = q11EdgeS003G039082P07 := by
  rw [q11EdgeS003G039082P07U_exact]
  exact q11EdgeS003G039082P07AtU_exact

end Li2Lean.P0.Q11Data
end
