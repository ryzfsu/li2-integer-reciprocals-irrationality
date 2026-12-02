/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G000.Coordinates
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
def q11EdgeS000G000082P04U : Rat := ((331279973521802558899 : Rat) / 200000029413683005000)
def q11EdgeS000G000082P04LogArgument : Rat := ((109746451706265213823161169927544364092201 : Rat) / 40000011765474067164747918625830025000000)
def q11EdgeS000G000082P04AtanArgument : Rat := ((331279973521802558899 : Rat) / 175640710000000000)
theorem q11EdgeS000G000082P04U_exact : q11EdgeS000G000082X - pinnedEdge 4 = q11EdgeS000G000082P04U := by
  have hBridge1 : q11EdgeS000G000082X = N3.frac (481279995582064812649) (200000029413683005000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481279995582064812649 : Int) * 32 - (24 : Int) * 200000029413683005000) * (200000029413683005000 : Int) = (331279973521802558899 : Int) * 200000029413683005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G000082X - pinnedEdge 4) = N3.frac (331279973521802558899) (200000029413683005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G000082P04U = N3.frac (331279973521802558899) (200000029413683005000) := rfl
  have hInt9 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (331279973521802558899 : Int) * 200000029413683005000 = (331279973521802558899 : Int) * 200000029413683005000 := rfl
  have hBridge12 : (q11EdgeS000G000082X - pinnedEdge 4) = q11EdgeS000G000082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G000082P04LogArgument_exact : q11EdgeS000G000082P04U ^ 2 + q11EdgeS000G000082Y ^ 2 = q11EdgeS000G000082P04LogArgument := by
  have hBridge1 : q11EdgeS000G000082P04U = N3.frac (331279973521802558899) (200000029413683005000) := rfl
  have hInt2 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (331279973521802558899 : Int) * (331279973521802558899 : Int) * (40000011765474067164747918625830025000000 : Int) = (109746420856606204519061169927544364092201 : Int) * 200000029413683005000 * 200000029413683005000 := rfl
  have hBridge6 : (q11EdgeS000G000082P04U * q11EdgeS000G000082P04U) = N3.frac (109746420856606204519061169927544364092201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P04U ^ 2) = (q11EdgeS000G000082P04U * q11EdgeS000G000082P04U) := pow_two q11EdgeS000G000082P04U
  have hBridge8 : (q11EdgeS000G000082P04U ^ 2) = N3.frac (109746420856606204519061169927544364092201) (40000011765474067164747918625830025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt10 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600000470618962686589916745033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35128142000000 : Int) * (35128142000000 : Int) * (1600000470618962686589916745033201 : Int) = (1233986360372164000000000000 : Int) * 40000005882736601 * 40000005882736601 := rfl
  have hBridge14 : (q11EdgeS000G000082Y * q11EdgeS000G000082Y) = N3.frac (1233986360372164000000000000) (1600000470618962686589916745033201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G000082Y ^ 2) = (q11EdgeS000G000082Y * q11EdgeS000G000082Y) := pow_two q11EdgeS000G000082Y
  have hBridge16 : (q11EdgeS000G000082Y ^ 2) = N3.frac (1233986360372164000000000000) (1600000470618962686589916745033201) := hBridge15.trans hBridge14
  have hInt17 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1600000470618962686589916745033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((109746420856606204519061169927544364092201 : Int) * 1600000470618962686589916745033201 + (1233986360372164000000000000 : Int) * 40000011765474067164747918625830025000000) * (40000011765474067164747918625830025000000 : Int) = (109746451706265213823161169927544364092201 : Int) * 40000011765474067164747918625830025000000 * 1600000470618962686589916745033201 := rfl
  have hBridge21 : ((q11EdgeS000G000082P04U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = N3.frac (109746451706265213823161169927544364092201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G000082P04LogArgument = N3.frac (109746451706265213823161169927544364092201) (40000011765474067164747918625830025000000) := rfl
  have hInt23 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (109746451706265213823161169927544364092201 : Int) * 40000011765474067164747918625830025000000 = (109746451706265213823161169927544364092201 : Int) * 40000011765474067164747918625830025000000 := rfl
  have hBridge26 : ((q11EdgeS000G000082P04U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = q11EdgeS000G000082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G000082P04AtanArgument_exact : q11EdgeS000G000082P04U / q11EdgeS000G000082Y = q11EdgeS000G000082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G000082P04U = N3.frac (331279973521802558899) (200000029413683005000) := rfl
  have hBridge2 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35128142000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (331279973521802558899 : Int) * 40000005882736601 * (175640710000000000 : Int) = (331279973521802558899 : Int) * 200000029413683005000 * (35128142000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G000082P04U / q11EdgeS000G000082Y) = N3.frac (331279973521802558899) (175640710000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G000082P04AtanArgument = N3.frac (331279973521802558899) (175640710000000000) := rfl
  have hInt10 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (331279973521802558899 : Int) * 175640710000000000 = (331279973521802558899 : Int) * 175640710000000000 := rfl
  have hBridge13 : (q11EdgeS000G000082P04U / q11EdgeS000G000082Y) = q11EdgeS000G000082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G000082P04LogK : Int := 2
def q11EdgeS000G000082P04LogDown : Rat := ((754171651659 : Rat) / 1099511627776)
def q11EdgeS000G000082P04LogUp : Rat := ((188542912915 : Rat) / 274877906944)
def q11EdgeS000G000082P04LogY : Rat := ((-345339976117 : Rat) / 1853683279435)
theorem q11EdgeS000G000082P04LogK_exact : logRed q11EdgeS000G000082P04LogArgument = q11EdgeS000G000082P04LogK := by
  have hBridge1 : q11EdgeS000G000082P04LogArgument = N3.frac (109746451706265213823161169927544364092201) (40000011765474067164747918625830025000000) := rfl
  have hInt2 : (40000011765474067164747918625830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5104286134014601452216770299837086252199 : Int) * 109746451706265213823161169927544364092201 + (14004428173321403268257600168405987475039 : Int) * 40000011765474067164747918625830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G000082P04LogArgument.num = (109746451706265213823161169927544364092201 : Int) ∧ q11EdgeS000G000082P04LogArgument.den = (40000011765474067164747918625830025000000 : Nat) := N3.canonical hInt2 (-5104286134014601452216770299837086252199) (14004428173321403268257600168405987475039) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 109746451706265213823161169927544364092201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (109746451706265213823161169927544364092201 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 109746451706265213823161169927544364092201 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40000011765474067164747918625830025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40000011765474067164747918625830025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40000011765474067164747918625830025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (160000047061896268658991674503320100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (109746451706265213823161169927544364092201 : Int) * 1 * (160000047061896268658991674503320100000000 : Int) = (109746451706265213823161169927544364092201 : Int) * 40000011765474067164747918625830025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G000082P04LogArgument / pow2z (2 : Int)) = N3.frac (109746451706265213823161169927544364092201) (160000047061896268658991674503320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (160000047061896268658991674503320100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160000047061896268658991674503320099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (109746451706265213823161169927544364092201 : Int) * 3 ≤ (4 : Int) * 160000047061896268658991674503320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 310760833128789433166483188230647307723397 rfl
  have hBridge42 : (q11EdgeS000G000082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (160000047061896268658991674503320100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160000047061896268658991674503320099999999 rfl
  have hInt45 : (2 : Int) * 160000047061896268658991674503320100000000 ≤ (109746451706265213823161169927544364092201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9239260995003104151500160775992892276603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G000082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G000082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G000082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 109746451706265213823161169927544364092201 : Int) - (Nat.log2 40000011765474067164747918625830025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G000082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G000082P04LogDown_exact : rdn (q11EdgeS000G000082P04LogArgument / pow2z q11EdgeS000G000082P04LogK) = q11EdgeS000G000082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G000082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G000082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P04LogArgument = N3.frac (109746451706265213823161169927544364092201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160000047061896268658991674503320100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109746451706265213823161169927544364092201 : Int) * 1 * (160000047061896268658991674503320100000000 : Int) = (109746451706265213823161169927544364092201 : Int) * 40000011765474067164747918625830025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P04LogArgument / pow2z q11EdgeS000G000082P04LogK) = N3.frac (109746451706265213823161169927544364092201) (160000047061896268658991674503320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160000047061896268658991674503320100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (754171651659 : Int) * 160000047061896268658991674503320100000000 ≤ (109746451706265213823161169927544364092201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7798729187685955331805445297680156574976 rfl
  have hInt18 : (109746451706265213823161169927544364092201 : Int) * 1099511627776 < ((754171651659 : Int)+1) * 160000047061896268658991674503320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152201317874210313327186229205639943425023 rfl
  have hBridge19 : (rdn (q11EdgeS000G000082P04LogArgument / pow2z q11EdgeS000G000082P04LogK)) = N3.frac (754171651659) 1099511627776 := root129_rdn_cert (754171651659 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082P04LogDown = N3.frac (754171651659) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754171651659 : Int) * 1099511627776 = (754171651659 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G000082P04LogArgument / pow2z q11EdgeS000G000082P04LogK)) = q11EdgeS000G000082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082P04LogUp_exact : rup (q11EdgeS000G000082P04LogArgument / pow2z q11EdgeS000G000082P04LogK) = q11EdgeS000G000082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G000082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G000082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P04LogArgument = N3.frac (109746451706265213823161169927544364092201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160000047061896268658991674503320100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109746451706265213823161169927544364092201 : Int) * 1 * (160000047061896268658991674503320100000000 : Int) = (109746451706265213823161169927544364092201 : Int) * 40000011765474067164747918625830025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P04LogArgument / pow2z q11EdgeS000G000082P04LogK) = N3.frac (109746451706265213823161169927544364092201) (160000047061896268658991674503320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160000047061896268658991674503320100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((754171651660 : Int)-1) * 160000047061896268658991674503320100000000 < (109746451706265213823161169927544364092201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7798729187685955331805445297680156574975 rfl
  have hInt18 : (109746451706265213823161169927544364092201 : Int) * 1099511627776 ≤ (754171651660 : Int) * 160000047061896268658991674503320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152201317874210313327186229205639943425024 rfl
  have hBridge19 : (rup (q11EdgeS000G000082P04LogArgument / pow2z q11EdgeS000G000082P04LogK)) = N3.frac (754171651660) 1099511627776 := root129_rup_cert (754171651660 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082P04LogUp = N3.frac (188542912915) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754171651660 : Int) * 274877906944 = (188542912915 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G000082P04LogArgument / pow2z q11EdgeS000G000082P04LogK)) = q11EdgeS000G000082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082P04LogY_exact : logCoordinate q11EdgeS000G000082P04LogDown = q11EdgeS000G000082P04LogY := by
  have hBridge1 : q11EdgeS000G000082P04LogDown = N3.frac (754171651659) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((754171651659 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-345339976117 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G000082P04LogDown - (1 : Rat)) = N3.frac (-345339976117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((754171651659 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1853683279435 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G000082P04LogDown + (1 : Rat)) = N3.frac (1853683279435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-345339976117 : Int) * 1099511627776 * (1853683279435 : Int) = (-345339976117 : Int) * 1099511627776 * (1853683279435 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G000082P04LogDown - (1 : Rat)) / (q11EdgeS000G000082P04LogDown + (1 : Rat))) = N3.frac (-345339976117) (1853683279435) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G000082P04LogDown = ((q11EdgeS000G000082P04LogDown - (1 : Rat)) / (q11EdgeS000G000082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G000082P04LogDown = N3.frac (-345339976117) (1853683279435) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G000082P04LogY = N3.frac (-345339976117) (1853683279435) := rfl
  have hInt23 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-345339976117 : Int) * 1853683279435 = (-345339976117 : Int) * 1853683279435 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G000082P04LogDown = q11EdgeS000G000082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G000082P04LogH0 : Rat := ((335884677123684925411720878195743599754174403294826781987796919302407906846057481280851536327526180555535524921240767926787612 : Rat) / 331962143329696828248528650399096658757160243739073766344925108061927497663471553482688022979827791216522685623675296455078125)
def q11EdgeS000G000082P04LogH1 : Rat := ((32890690010473233503028652175451423694189399473991493217620987018128152512869683489487648313889671783 : Rat) / 96608979567273533429929050834901100385516361038777448000349282988736305002377784745391357690020703125)
def q11EdgeS000G000082P04LogH2 : Rat := ((5766380651183144667231336063282150612544109941761759860472168107718486594272 : Rat) / 28115540041444637566447106145670863759770001406541584733109541853557719328125)
def q11EdgeS000G000082P04LogH3 : Rat := ((1201350028299903162019473001995350294148931653196223 : Rat) / 8182299361433835895786936036311151127919601448233125)
def q11EdgeS000G000082P04LogH4 : Rat := ((38870895996966270406690676 : Rat) / 340178028345232733098003275)
def q11EdgeS000G000082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082P04LogP1 : Rat := ((119259699104490130397689 : Rat) / 3436141700456896293919225)
def q11EdgeS000G000082P04LogP2 : Rat := ((14222875830493524010316468221748050777296540721 : Rat) / 11807069785618810816431365131762122839710824600625)
def q11EdgeS000G000082P04LogP3 : Rat := ((1696215891945182845078022449017965965307170063732780133059867712793769 : Rat) / 40570764850569462577845752013955070360418472448111954881831950726634515625)
def q11EdgeS000G000082P04LogP4 : Rat := ((202290196889636850335953098992885712931816850120609731770489409248271813444600316833211199841 : Rat) / 139406896922472631212018832373594661450961559940515797980301995654742142860574003961603690750390625)
def q11EdgeS000G000082P04LogP5 : Rat := ((24125068012846156041546151719245825626573234273281980402853641889215444895636473697531405017379589848924998183567449 : Rat) / 479021851846604369766996609522506001092583324298807743643470574403935783064172515848034665194556697282139517494480947265625)
def q11EdgeS000G000082P04LogP6 : Rat := ((2877148352087392205337236236387807415381777673641214576310196696620492220812721691022105039917190431772463289565325841817711212403125225361 : Rat) / 1645986960560202587173633936686736885287940071705537397736311162101283955559365140347873249911169651288735005160664603466126729796156797578369140625)
theorem q11EdgeS000G000082P04LogH6_exact : hsum (q11EdgeS000G000082P04LogY ^ 2) 6 0 = q11EdgeS000G000082P04LogH6 := by
  have hBridge1 : q11EdgeS000G000082P04LogY = N3.frac (-345339976117) (1853683279435) := rfl
  have hInt2 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345339976117 : Int) * (-345339976117 : Int) * (3436141700456896293919225 : Int) = (119259699104490130397689 : Int) * 1853683279435 * 1853683279435 := rfl
  have hBridge6 : (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) = N3.frac (119259699104490130397689) (3436141700456896293919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P04LogY ^ 2) = (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) := pow_two q11EdgeS000G000082P04LogY
  have hBridge8 : (q11EdgeS000G000082P04LogY ^ 2) = N3.frac (119259699104490130397689) (3436141700456896293919225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G000082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G000082P04LogH5_exact : hsum (q11EdgeS000G000082P04LogY ^ 2) 5 1 = q11EdgeS000G000082P04LogH5 := by
  have hBridge1 : q11EdgeS000G000082P04LogY = N3.frac (-345339976117) (1853683279435) := rfl
  have hInt2 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345339976117 : Int) * (-345339976117 : Int) * (3436141700456896293919225 : Int) = (119259699104490130397689 : Int) * 1853683279435 * 1853683279435 := rfl
  have hBridge6 : (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) = N3.frac (119259699104490130397689) (3436141700456896293919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P04LogY ^ 2) = (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) := pow_two q11EdgeS000G000082P04LogY
  have hBridge8 : (q11EdgeS000G000082P04LogY ^ 2) = N3.frac (119259699104490130397689) (3436141700456896293919225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119259699104490130397689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3436141700456896293919225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G000082P04LogY ^ 2) * q11EdgeS000G000082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082P04LogY ^ 2) * q11EdgeS000G000082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082P04LogY ^ 2) * q11EdgeS000G000082P04LogH6)) = q11EdgeS000G000082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P04LogY ^ 2) 5 0 q11EdgeS000G000082P04LogH6 q11EdgeS000G000082P04LogH5 q11EdgeS000G000082P04LogH6_exact hBridge32
theorem q11EdgeS000G000082P04LogH4_exact : hsum (q11EdgeS000G000082P04LogY ^ 2) 4 2 = q11EdgeS000G000082P04LogH4 := by
  have hBridge1 : q11EdgeS000G000082P04LogY = N3.frac (-345339976117) (1853683279435) := rfl
  have hInt2 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345339976117 : Int) * (-345339976117 : Int) * (3436141700456896293919225 : Int) = (119259699104490130397689 : Int) * 1853683279435 * 1853683279435 := rfl
  have hBridge6 : (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) = N3.frac (119259699104490130397689) (3436141700456896293919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P04LogY ^ 2) = (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) := pow_two q11EdgeS000G000082P04LogY
  have hBridge8 : (q11EdgeS000G000082P04LogY ^ 2) = N3.frac (119259699104490130397689) (3436141700456896293919225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P04LogH4 = N3.frac (38870895996966270406690676) (340178028345232733098003275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37797558705025859233111475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119259699104490130397689 : Int) * (1 : Int) * (37797558705025859233111475 : Int) = (119259699104490130397689 : Int) * 3436141700456896293919225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G000082P04LogY ^ 2) * q11EdgeS000G000082P04LogH5) = N3.frac (119259699104490130397689) (37797558705025859233111475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37797558705025859233111475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (340178028345232733098003275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37797558705025859233111475 + (119259699104490130397689 : Int) * 9) * (340178028345232733098003275 : Int) = (38870895996966270406690676 : Int) * 9 * 37797558705025859233111475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082P04LogY ^ 2) * q11EdgeS000G000082P04LogH5)) = N3.frac (38870895996966270406690676) (340178028345232733098003275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (340178028345232733098003275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (340178028345232733098003275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38870895996966270406690676 : Int) * 340178028345232733098003275 = (38870895996966270406690676 : Int) * 340178028345232733098003275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082P04LogY ^ 2) * q11EdgeS000G000082P04LogH5)) = q11EdgeS000G000082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P04LogY ^ 2) 4 1 q11EdgeS000G000082P04LogH5 q11EdgeS000G000082P04LogH4 q11EdgeS000G000082P04LogH5_exact hBridge32
theorem q11EdgeS000G000082P04LogH3_exact : hsum (q11EdgeS000G000082P04LogY ^ 2) 3 3 = q11EdgeS000G000082P04LogH3 := by
  have hBridge1 : q11EdgeS000G000082P04LogY = N3.frac (-345339976117) (1853683279435) := rfl
  have hInt2 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345339976117 : Int) * (-345339976117 : Int) * (3436141700456896293919225 : Int) = (119259699104490130397689 : Int) * 1853683279435 * 1853683279435 := rfl
  have hBridge6 : (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) = N3.frac (119259699104490130397689) (3436141700456896293919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P04LogY ^ 2) = (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) := pow_two q11EdgeS000G000082P04LogY
  have hBridge8 : (q11EdgeS000G000082P04LogY ^ 2) = N3.frac (119259699104490130397689) (3436141700456896293919225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P04LogH3 = N3.frac (1201350028299903162019473001995350294148931653196223) (8182299361433835895786936036311151127919601448233125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P04LogH4 = N3.frac (38870895996966270406690676) (340178028345232733098003275) := rfl
  have hInt19 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (340178028345232733098003275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1168899908776262270826705148044450161131371635461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119259699104490130397689 : Int) * (38870895996966270406690676 : Int) * (1168899908776262270826705148044450161131371635461875 : Int) = (4635731360520127313252550564414304716794288247764 : Int) * 3436141700456896293919225 * 340178028345232733098003275 := rfl
  have hBridge23 : ((q11EdgeS000G000082P04LogY ^ 2) * q11EdgeS000G000082P04LogH4) = N3.frac (4635731360520127313252550564414304716794288247764) (1168899908776262270826705148044450161131371635461875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1168899908776262270826705148044450161131371635461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8182299361433835895786936036311151127919601448233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1168899908776262270826705148044450161131371635461875 + (4635731360520127313252550564414304716794288247764 : Int) * 7) * (8182299361433835895786936036311151127919601448233125 : Int) = (1201350028299903162019473001995350294148931653196223 : Int) * 7 * 1168899908776262270826705148044450161131371635461875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082P04LogY ^ 2) * q11EdgeS000G000082P04LogH4)) = N3.frac (1201350028299903162019473001995350294148931653196223) (8182299361433835895786936036311151127919601448233125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8182299361433835895786936036311151127919601448233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8182299361433835895786936036311151127919601448233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1201350028299903162019473001995350294148931653196223 : Int) * 8182299361433835895786936036311151127919601448233125 = (1201350028299903162019473001995350294148931653196223 : Int) * 8182299361433835895786936036311151127919601448233125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082P04LogY ^ 2) * q11EdgeS000G000082P04LogH4)) = q11EdgeS000G000082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P04LogY ^ 2) 3 2 q11EdgeS000G000082P04LogH4 q11EdgeS000G000082P04LogH3 q11EdgeS000G000082P04LogH4_exact hBridge32
theorem q11EdgeS000G000082P04LogH2_exact : hsum (q11EdgeS000G000082P04LogY ^ 2) 2 4 = q11EdgeS000G000082P04LogH2 := by
  have hBridge1 : q11EdgeS000G000082P04LogY = N3.frac (-345339976117) (1853683279435) := rfl
  have hInt2 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345339976117 : Int) * (-345339976117 : Int) * (3436141700456896293919225 : Int) = (119259699104490130397689 : Int) * 1853683279435 * 1853683279435 := rfl
  have hBridge6 : (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) = N3.frac (119259699104490130397689) (3436141700456896293919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P04LogY ^ 2) = (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) := pow_two q11EdgeS000G000082P04LogY
  have hBridge8 : (q11EdgeS000G000082P04LogY ^ 2) = N3.frac (119259699104490130397689) (3436141700456896293919225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P04LogH2 = N3.frac (5766380651183144667231336063282150612544109941761759860472168107718486594272) (28115540041444637566447106145670863759770001406541584733109541853557719328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P04LogH3 = N3.frac (1201350028299903162019473001995350294148931653196223) (8182299361433835895786936036311151127919601448233125) := rfl
  have hInt19 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8182299361433835895786936036311151127919601448233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28115540041444637566447106145670863759770001406541584733109541853557719328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119259699104490130397689 : Int) * (1201350028299903162019473001995350294148931653196223 : Int) * (28115540041444637566447106145670863759770001406541584733109541853557719328125 : Int) = (143272642894217153941914834147977860590109660453442913850259737006942728647 : Int) * 3436141700456896293919225 * 8182299361433835895786936036311151127919601448233125 := rfl
  have hBridge23 : ((q11EdgeS000G000082P04LogY ^ 2) * q11EdgeS000G000082P04LogH3) = N3.frac (143272642894217153941914834147977860590109660453442913850259737006942728647) (28115540041444637566447106145670863759770001406541584733109541853557719328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28115540041444637566447106145670863759770001406541584733109541853557719328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28115540041444637566447106145670863759770001406541584733109541853557719328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28115540041444637566447106145670863759770001406541584733109541853557719328125 + (143272642894217153941914834147977860590109660453442913850259737006942728647 : Int) * 5) * (28115540041444637566447106145670863759770001406541584733109541853557719328125 : Int) = (5766380651183144667231336063282150612544109941761759860472168107718486594272 : Int) * 5 * 28115540041444637566447106145670863759770001406541584733109541853557719328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082P04LogY ^ 2) * q11EdgeS000G000082P04LogH3)) = N3.frac (5766380651183144667231336063282150612544109941761759860472168107718486594272) (28115540041444637566447106145670863759770001406541584733109541853557719328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28115540041444637566447106145670863759770001406541584733109541853557719328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28115540041444637566447106145670863759770001406541584733109541853557719328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5766380651183144667231336063282150612544109941761759860472168107718486594272 : Int) * 28115540041444637566447106145670863759770001406541584733109541853557719328125 = (5766380651183144667231336063282150612544109941761759860472168107718486594272 : Int) * 28115540041444637566447106145670863759770001406541584733109541853557719328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082P04LogY ^ 2) * q11EdgeS000G000082P04LogH3)) = q11EdgeS000G000082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P04LogY ^ 2) 2 3 q11EdgeS000G000082P04LogH3 q11EdgeS000G000082P04LogH2 q11EdgeS000G000082P04LogH3_exact hBridge32
theorem q11EdgeS000G000082P04LogH1_exact : hsum (q11EdgeS000G000082P04LogY ^ 2) 1 5 = q11EdgeS000G000082P04LogH1 := by
  have hBridge1 : q11EdgeS000G000082P04LogY = N3.frac (-345339976117) (1853683279435) := rfl
  have hInt2 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345339976117 : Int) * (-345339976117 : Int) * (3436141700456896293919225 : Int) = (119259699104490130397689 : Int) * 1853683279435 * 1853683279435 := rfl
  have hBridge6 : (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) = N3.frac (119259699104490130397689) (3436141700456896293919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P04LogY ^ 2) = (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) := pow_two q11EdgeS000G000082P04LogY
  have hBridge8 : (q11EdgeS000G000082P04LogY ^ 2) = N3.frac (119259699104490130397689) (3436141700456896293919225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P04LogH1 = N3.frac (32890690010473233503028652175451423694189399473991493217620987018128152512869683489487648313889671783) (96608979567273533429929050834901100385516361038777448000349282988736305002377784745391357690020703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P04LogH2 = N3.frac (5766380651183144667231336063282150612544109941761759860472168107718486594272) (28115540041444637566447106145670863759770001406541584733109541853557719328125) := rfl
  have hInt19 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28115540041444637566447106145670863759770001406541584733109541853557719328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (96608979567273533429929050834901100385516361038777448000349282988736305002377784745391357690020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119259699104490130397689 : Int) * (5766380651183144667231336063282150612544109941761759860472168107718486594272 : Int) * (96608979567273533429929050834901100385516361038777448000349282988736305002377784745391357690020703125 : Int) = (687696821382055693052301897151056899017279127732343884171226021882717512077088574357195750549437408 : Int) * 3436141700456896293919225 * 28115540041444637566447106145670863759770001406541584733109541853557719328125 := rfl
  have hBridge23 : ((q11EdgeS000G000082P04LogY ^ 2) * q11EdgeS000G000082P04LogH2) = N3.frac (687696821382055693052301897151056899017279127732343884171226021882717512077088574357195750549437408) (96608979567273533429929050834901100385516361038777448000349282988736305002377784745391357690020703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96608979567273533429929050834901100385516361038777448000349282988736305002377784745391357690020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96608979567273533429929050834901100385516361038777448000349282988736305002377784745391357690020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 96608979567273533429929050834901100385516361038777448000349282988736305002377784745391357690020703125 + (687696821382055693052301897151056899017279127732343884171226021882717512077088574357195750549437408 : Int) * 3) * (96608979567273533429929050834901100385516361038777448000349282988736305002377784745391357690020703125 : Int) = (32890690010473233503028652175451423694189399473991493217620987018128152512869683489487648313889671783 : Int) * 3 * 96608979567273533429929050834901100385516361038777448000349282988736305002377784745391357690020703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082P04LogY ^ 2) * q11EdgeS000G000082P04LogH2)) = N3.frac (32890690010473233503028652175451423694189399473991493217620987018128152512869683489487648313889671783) (96608979567273533429929050834901100385516361038777448000349282988736305002377784745391357690020703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96608979567273533429929050834901100385516361038777448000349282988736305002377784745391357690020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96608979567273533429929050834901100385516361038777448000349282988736305002377784745391357690020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32890690010473233503028652175451423694189399473991493217620987018128152512869683489487648313889671783 : Int) * 96608979567273533429929050834901100385516361038777448000349282988736305002377784745391357690020703125 = (32890690010473233503028652175451423694189399473991493217620987018128152512869683489487648313889671783 : Int) * 96608979567273533429929050834901100385516361038777448000349282988736305002377784745391357690020703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082P04LogY ^ 2) * q11EdgeS000G000082P04LogH2)) = q11EdgeS000G000082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P04LogY ^ 2) 1 4 q11EdgeS000G000082P04LogH2 q11EdgeS000G000082P04LogH1 q11EdgeS000G000082P04LogH2_exact hBridge32
theorem q11EdgeS000G000082P04LogH0_exact : hsum (q11EdgeS000G000082P04LogY ^ 2) 0 6 = q11EdgeS000G000082P04LogH0 := by
  have hBridge1 : q11EdgeS000G000082P04LogY = N3.frac (-345339976117) (1853683279435) := rfl
  have hInt2 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345339976117 : Int) * (-345339976117 : Int) * (3436141700456896293919225 : Int) = (119259699104490130397689 : Int) * 1853683279435 * 1853683279435 := rfl
  have hBridge6 : (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) = N3.frac (119259699104490130397689) (3436141700456896293919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P04LogY ^ 2) = (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) := pow_two q11EdgeS000G000082P04LogY
  have hBridge8 : (q11EdgeS000G000082P04LogY ^ 2) = N3.frac (119259699104490130397689) (3436141700456896293919225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P04LogH0 = N3.frac (335884677123684925411720878195743599754174403294826781987796919302407906846057481280851536327526180555535524921240767926787612) (331962143329696828248528650399096658757160243739073766344925108061927497663471553482688022979827791216522685623675296455078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P04LogH1 = N3.frac (32890690010473233503028652175451423694189399473991493217620987018128152512869683489487648313889671783) (96608979567273533429929050834901100385516361038777448000349282988736305002377784745391357690020703125) := rfl
  have hInt19 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96608979567273533429929050834901100385516361038777448000349282988736305002377784745391357690020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (331962143329696828248528650399096658757160243739073766344925108061927497663471553482688022979827791216522685623675296455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119259699104490130397689 : Int) * (32890690010473233503028652175451423694189399473991493217620987018128152512869683489487648313889671783 : Int) * (331962143329696828248528650399096658757160243739073766344925108061927497663471553482688022979827791216522685623675296455078125 : Int) = (3922533793988097163192227796646940997014159555753015642871811240480409182585927798163513347698389339012839297565471471709487 : Int) * 3436141700456896293919225 * 96608979567273533429929050834901100385516361038777448000349282988736305002377784745391357690020703125 := rfl
  have hBridge23 : ((q11EdgeS000G000082P04LogY ^ 2) * q11EdgeS000G000082P04LogH1) = N3.frac (3922533793988097163192227796646940997014159555753015642871811240480409182585927798163513347698389339012839297565471471709487) (331962143329696828248528650399096658757160243739073766344925108061927497663471553482688022979827791216522685623675296455078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (331962143329696828248528650399096658757160243739073766344925108061927497663471553482688022979827791216522685623675296455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (331962143329696828248528650399096658757160243739073766344925108061927497663471553482688022979827791216522685623675296455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 331962143329696828248528650399096658757160243739073766344925108061927497663471553482688022979827791216522685623675296455078125 + (3922533793988097163192227796646940997014159555753015642871811240480409182585927798163513347698389339012839297565471471709487 : Int) * 1) * (331962143329696828248528650399096658757160243739073766344925108061927497663471553482688022979827791216522685623675296455078125 : Int) = (335884677123684925411720878195743599754174403294826781987796919302407906846057481280851536327526180555535524921240767926787612 : Int) * 1 * 331962143329696828248528650399096658757160243739073766344925108061927497663471553482688022979827791216522685623675296455078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082P04LogY ^ 2) * q11EdgeS000G000082P04LogH1)) = N3.frac (335884677123684925411720878195743599754174403294826781987796919302407906846057481280851536327526180555535524921240767926787612) (331962143329696828248528650399096658757160243739073766344925108061927497663471553482688022979827791216522685623675296455078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (331962143329696828248528650399096658757160243739073766344925108061927497663471553482688022979827791216522685623675296455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (331962143329696828248528650399096658757160243739073766344925108061927497663471553482688022979827791216522685623675296455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (335884677123684925411720878195743599754174403294826781987796919302407906846057481280851536327526180555535524921240767926787612 : Int) * 331962143329696828248528650399096658757160243739073766344925108061927497663471553482688022979827791216522685623675296455078125 = (335884677123684925411720878195743599754174403294826781987796919302407906846057481280851536327526180555535524921240767926787612 : Int) * 331962143329696828248528650399096658757160243739073766344925108061927497663471553482688022979827791216522685623675296455078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082P04LogY ^ 2) * q11EdgeS000G000082P04LogH1)) = q11EdgeS000G000082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P04LogY ^ 2) 0 5 q11EdgeS000G000082P04LogH1 q11EdgeS000G000082P04LogH0 q11EdgeS000G000082P04LogH1_exact hBridge32
theorem q11EdgeS000G000082P04LogP0_exact : (q11EdgeS000G000082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G000082P04LogP0 := by
  have hBridge1 : q11EdgeS000G000082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G000082P04LogP1_exact : (q11EdgeS000G000082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G000082P04LogP1 := by
  have hBridge1 : q11EdgeS000G000082P04LogP1 = N3.frac (119259699104490130397689) (3436141700456896293919225) := rfl
  have hBridge2 : q11EdgeS000G000082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082P04LogY = N3.frac (-345339976117) (1853683279435) := rfl
  have hInt4 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345339976117 : Int) * (-345339976117 : Int) * (3436141700456896293919225 : Int) = (119259699104490130397689 : Int) * 1853683279435 * 1853683279435 := rfl
  have hBridge8 : (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) = N3.frac (119259699104490130397689) (3436141700456896293919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P04LogY ^ 2) = (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) := pow_two q11EdgeS000G000082P04LogY
  have hBridge10 : (q11EdgeS000G000082P04LogY ^ 2) = N3.frac (119259699104490130397689) (3436141700456896293919225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119259699104490130397689 : Int) * (3436141700456896293919225 : Int) = (119259699104490130397689 : Int) * 1 * 3436141700456896293919225 := rfl
  have hBridge15 : (q11EdgeS000G000082P04LogP0 * (q11EdgeS000G000082P04LogY ^ 2)) = N3.frac (119259699104490130397689) (3436141700456896293919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119259699104490130397689 : Int) * 3436141700456896293919225 = (119259699104490130397689 : Int) * 3436141700456896293919225 := rfl
  have hBridge19 : (q11EdgeS000G000082P04LogP0 * (q11EdgeS000G000082P04LogY ^ 2)) = q11EdgeS000G000082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P04LogY ^ 2) 0 q11EdgeS000G000082P04LogP0 q11EdgeS000G000082P04LogP1 q11EdgeS000G000082P04LogP0_exact hBridge19
theorem q11EdgeS000G000082P04LogP2_exact : (q11EdgeS000G000082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G000082P04LogP2 := by
  have hBridge1 : q11EdgeS000G000082P04LogP2 = N3.frac (14222875830493524010316468221748050777296540721) (11807069785618810816431365131762122839710824600625) := rfl
  have hBridge2 : q11EdgeS000G000082P04LogP1 = N3.frac (119259699104490130397689) (3436141700456896293919225) := rfl
  have hBridge3 : q11EdgeS000G000082P04LogY = N3.frac (-345339976117) (1853683279435) := rfl
  have hInt4 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345339976117 : Int) * (-345339976117 : Int) * (3436141700456896293919225 : Int) = (119259699104490130397689 : Int) * 1853683279435 * 1853683279435 := rfl
  have hBridge8 : (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) = N3.frac (119259699104490130397689) (3436141700456896293919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P04LogY ^ 2) = (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) := pow_two q11EdgeS000G000082P04LogY
  have hBridge10 : (q11EdgeS000G000082P04LogY ^ 2) = N3.frac (119259699104490130397689) (3436141700456896293919225) := hBridge9.trans hBridge8
  have hInt11 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11807069785618810816431365131762122839710824600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119259699104490130397689 : Int) * (119259699104490130397689 : Int) * (11807069785618810816431365131762122839710824600625 : Int) = (14222875830493524010316468221748050777296540721 : Int) * 3436141700456896293919225 * 3436141700456896293919225 := rfl
  have hBridge15 : (q11EdgeS000G000082P04LogP1 * (q11EdgeS000G000082P04LogY ^ 2)) = N3.frac (14222875830493524010316468221748050777296540721) (11807069785618810816431365131762122839710824600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11807069785618810816431365131762122839710824600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11807069785618810816431365131762122839710824600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14222875830493524010316468221748050777296540721 : Int) * 11807069785618810816431365131762122839710824600625 = (14222875830493524010316468221748050777296540721 : Int) * 11807069785618810816431365131762122839710824600625 := rfl
  have hBridge19 : (q11EdgeS000G000082P04LogP1 * (q11EdgeS000G000082P04LogY ^ 2)) = q11EdgeS000G000082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P04LogY ^ 2) 1 q11EdgeS000G000082P04LogP1 q11EdgeS000G000082P04LogP2 q11EdgeS000G000082P04LogP1_exact hBridge19
theorem q11EdgeS000G000082P04LogP3_exact : (q11EdgeS000G000082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G000082P04LogP3 := by
  have hBridge1 : q11EdgeS000G000082P04LogP3 = N3.frac (1696215891945182845078022449017965965307170063732780133059867712793769) (40570764850569462577845752013955070360418472448111954881831950726634515625) := rfl
  have hBridge2 : q11EdgeS000G000082P04LogP2 = N3.frac (14222875830493524010316468221748050777296540721) (11807069785618810816431365131762122839710824600625) := rfl
  have hBridge3 : q11EdgeS000G000082P04LogY = N3.frac (-345339976117) (1853683279435) := rfl
  have hInt4 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345339976117 : Int) * (-345339976117 : Int) * (3436141700456896293919225 : Int) = (119259699104490130397689 : Int) * 1853683279435 * 1853683279435 := rfl
  have hBridge8 : (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) = N3.frac (119259699104490130397689) (3436141700456896293919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P04LogY ^ 2) = (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) := pow_two q11EdgeS000G000082P04LogY
  have hBridge10 : (q11EdgeS000G000082P04LogY ^ 2) = N3.frac (119259699104490130397689) (3436141700456896293919225) := hBridge9.trans hBridge8
  have hInt11 : (11807069785618810816431365131762122839710824600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40570764850569462577845752013955070360418472448111954881831950726634515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14222875830493524010316468221748050777296540721 : Int) * (119259699104490130397689 : Int) * (40570764850569462577845752013955070360418472448111954881831950726634515625 : Int) = (1696215891945182845078022449017965965307170063732780133059867712793769 : Int) * 11807069785618810816431365131762122839710824600625 * 3436141700456896293919225 := rfl
  have hBridge15 : (q11EdgeS000G000082P04LogP2 * (q11EdgeS000G000082P04LogY ^ 2)) = N3.frac (1696215891945182845078022449017965965307170063732780133059867712793769) (40570764850569462577845752013955070360418472448111954881831950726634515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40570764850569462577845752013955070360418472448111954881831950726634515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40570764850569462577845752013955070360418472448111954881831950726634515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1696215891945182845078022449017965965307170063732780133059867712793769 : Int) * 40570764850569462577845752013955070360418472448111954881831950726634515625 = (1696215891945182845078022449017965965307170063732780133059867712793769 : Int) * 40570764850569462577845752013955070360418472448111954881831950726634515625 := rfl
  have hBridge19 : (q11EdgeS000G000082P04LogP2 * (q11EdgeS000G000082P04LogY ^ 2)) = q11EdgeS000G000082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P04LogY ^ 2) 2 q11EdgeS000G000082P04LogP2 q11EdgeS000G000082P04LogP3 q11EdgeS000G000082P04LogP2_exact hBridge19
theorem q11EdgeS000G000082P04LogP4_exact : (q11EdgeS000G000082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G000082P04LogP4 := by
  have hBridge1 : q11EdgeS000G000082P04LogP4 = N3.frac (202290196889636850335953098992885712931816850120609731770489409248271813444600316833211199841) (139406896922472631212018832373594661450961559940515797980301995654742142860574003961603690750390625) := rfl
  have hBridge2 : q11EdgeS000G000082P04LogP3 = N3.frac (1696215891945182845078022449017965965307170063732780133059867712793769) (40570764850569462577845752013955070360418472448111954881831950726634515625) := rfl
  have hBridge3 : q11EdgeS000G000082P04LogY = N3.frac (-345339976117) (1853683279435) := rfl
  have hInt4 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345339976117 : Int) * (-345339976117 : Int) * (3436141700456896293919225 : Int) = (119259699104490130397689 : Int) * 1853683279435 * 1853683279435 := rfl
  have hBridge8 : (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) = N3.frac (119259699104490130397689) (3436141700456896293919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P04LogY ^ 2) = (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) := pow_two q11EdgeS000G000082P04LogY
  have hBridge10 : (q11EdgeS000G000082P04LogY ^ 2) = N3.frac (119259699104490130397689) (3436141700456896293919225) := hBridge9.trans hBridge8
  have hInt11 : (40570764850569462577845752013955070360418472448111954881831950726634515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139406896922472631212018832373594661450961559940515797980301995654742142860574003961603690750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1696215891945182845078022449017965965307170063732780133059867712793769 : Int) * (119259699104490130397689 : Int) * (139406896922472631212018832373594661450961559940515797980301995654742142860574003961603690750390625 : Int) = (202290196889636850335953098992885712931816850120609731770489409248271813444600316833211199841 : Int) * 40570764850569462577845752013955070360418472448111954881831950726634515625 * 3436141700456896293919225 := rfl
  have hBridge15 : (q11EdgeS000G000082P04LogP3 * (q11EdgeS000G000082P04LogY ^ 2)) = N3.frac (202290196889636850335953098992885712931816850120609731770489409248271813444600316833211199841) (139406896922472631212018832373594661450961559940515797980301995654742142860574003961603690750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139406896922472631212018832373594661450961559940515797980301995654742142860574003961603690750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139406896922472631212018832373594661450961559940515797980301995654742142860574003961603690750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202290196889636850335953098992885712931816850120609731770489409248271813444600316833211199841 : Int) * 139406896922472631212018832373594661450961559940515797980301995654742142860574003961603690750390625 = (202290196889636850335953098992885712931816850120609731770489409248271813444600316833211199841 : Int) * 139406896922472631212018832373594661450961559940515797980301995654742142860574003961603690750390625 := rfl
  have hBridge19 : (q11EdgeS000G000082P04LogP3 * (q11EdgeS000G000082P04LogY ^ 2)) = q11EdgeS000G000082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P04LogY ^ 2) 3 q11EdgeS000G000082P04LogP3 q11EdgeS000G000082P04LogP4 q11EdgeS000G000082P04LogP3_exact hBridge19
theorem q11EdgeS000G000082P04LogP5_exact : (q11EdgeS000G000082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G000082P04LogP5 := by
  have hBridge1 : q11EdgeS000G000082P04LogP5 = N3.frac (24125068012846156041546151719245825626573234273281980402853641889215444895636473697531405017379589848924998183567449) (479021851846604369766996609522506001092583324298807743643470574403935783064172515848034665194556697282139517494480947265625) := rfl
  have hBridge2 : q11EdgeS000G000082P04LogP4 = N3.frac (202290196889636850335953098992885712931816850120609731770489409248271813444600316833211199841) (139406896922472631212018832373594661450961559940515797980301995654742142860574003961603690750390625) := rfl
  have hBridge3 : q11EdgeS000G000082P04LogY = N3.frac (-345339976117) (1853683279435) := rfl
  have hInt4 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345339976117 : Int) * (-345339976117 : Int) * (3436141700456896293919225 : Int) = (119259699104490130397689 : Int) * 1853683279435 * 1853683279435 := rfl
  have hBridge8 : (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) = N3.frac (119259699104490130397689) (3436141700456896293919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P04LogY ^ 2) = (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) := pow_two q11EdgeS000G000082P04LogY
  have hBridge10 : (q11EdgeS000G000082P04LogY ^ 2) = N3.frac (119259699104490130397689) (3436141700456896293919225) := hBridge9.trans hBridge8
  have hInt11 : (139406896922472631212018832373594661450961559940515797980301995654742142860574003961603690750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (479021851846604369766996609522506001092583324298807743643470574403935783064172515848034665194556697282139517494480947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202290196889636850335953098992885712931816850120609731770489409248271813444600316833211199841 : Int) * (119259699104490130397689 : Int) * (479021851846604369766996609522506001092583324298807743643470574403935783064172515848034665194556697282139517494480947265625 : Int) = (24125068012846156041546151719245825626573234273281980402853641889215444895636473697531405017379589848924998183567449 : Int) * 139406896922472631212018832373594661450961559940515797980301995654742142860574003961603690750390625 * 3436141700456896293919225 := rfl
  have hBridge15 : (q11EdgeS000G000082P04LogP4 * (q11EdgeS000G000082P04LogY ^ 2)) = N3.frac (24125068012846156041546151719245825626573234273281980402853641889215444895636473697531405017379589848924998183567449) (479021851846604369766996609522506001092583324298807743643470574403935783064172515848034665194556697282139517494480947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (479021851846604369766996609522506001092583324298807743643470574403935783064172515848034665194556697282139517494480947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (479021851846604369766996609522506001092583324298807743643470574403935783064172515848034665194556697282139517494480947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24125068012846156041546151719245825626573234273281980402853641889215444895636473697531405017379589848924998183567449 : Int) * 479021851846604369766996609522506001092583324298807743643470574403935783064172515848034665194556697282139517494480947265625 = (24125068012846156041546151719245825626573234273281980402853641889215444895636473697531405017379589848924998183567449 : Int) * 479021851846604369766996609522506001092583324298807743643470574403935783064172515848034665194556697282139517494480947265625 := rfl
  have hBridge19 : (q11EdgeS000G000082P04LogP4 * (q11EdgeS000G000082P04LogY ^ 2)) = q11EdgeS000G000082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P04LogY ^ 2) 4 q11EdgeS000G000082P04LogP4 q11EdgeS000G000082P04LogP5 q11EdgeS000G000082P04LogP4_exact hBridge19
theorem q11EdgeS000G000082P04LogP6_exact : (q11EdgeS000G000082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G000082P04LogP6 := by
  have hBridge1 : q11EdgeS000G000082P04LogP6 = N3.frac (2877148352087392205337236236387807415381777673641214576310196696620492220812721691022105039917190431772463289565325841817711212403125225361) (1645986960560202587173633936686736885287940071705537397736311162101283955559365140347873249911169651288735005160664603466126729796156797578369140625) := rfl
  have hBridge2 : q11EdgeS000G000082P04LogP5 = N3.frac (24125068012846156041546151719245825626573234273281980402853641889215444895636473697531405017379589848924998183567449) (479021851846604369766996609522506001092583324298807743643470574403935783064172515848034665194556697282139517494480947265625) := rfl
  have hBridge3 : q11EdgeS000G000082P04LogY = N3.frac (-345339976117) (1853683279435) := rfl
  have hInt4 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345339976117 : Int) * (-345339976117 : Int) * (3436141700456896293919225 : Int) = (119259699104490130397689 : Int) * 1853683279435 * 1853683279435 := rfl
  have hBridge8 : (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) = N3.frac (119259699104490130397689) (3436141700456896293919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P04LogY ^ 2) = (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) := pow_two q11EdgeS000G000082P04LogY
  have hBridge10 : (q11EdgeS000G000082P04LogY ^ 2) = N3.frac (119259699104490130397689) (3436141700456896293919225) := hBridge9.trans hBridge8
  have hInt11 : (479021851846604369766996609522506001092583324298807743643470574403935783064172515848034665194556697282139517494480947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1645986960560202587173633936686736885287940071705537397736311162101283955559365140347873249911169651288735005160664603466126729796156797578369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24125068012846156041546151719245825626573234273281980402853641889215444895636473697531405017379589848924998183567449 : Int) * (119259699104490130397689 : Int) * (1645986960560202587173633936686736885287940071705537397736311162101283955559365140347873249911169651288735005160664603466126729796156797578369140625 : Int) = (2877148352087392205337236236387807415381777673641214576310196696620492220812721691022105039917190431772463289565325841817711212403125225361 : Int) * 479021851846604369766996609522506001092583324298807743643470574403935783064172515848034665194556697282139517494480947265625 * 3436141700456896293919225 := rfl
  have hBridge15 : (q11EdgeS000G000082P04LogP5 * (q11EdgeS000G000082P04LogY ^ 2)) = N3.frac (2877148352087392205337236236387807415381777673641214576310196696620492220812721691022105039917190431772463289565325841817711212403125225361) (1645986960560202587173633936686736885287940071705537397736311162101283955559365140347873249911169651288735005160664603466126729796156797578369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1645986960560202587173633936686736885287940071705537397736311162101283955559365140347873249911169651288735005160664603466126729796156797578369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1645986960560202587173633936686736885287940071705537397736311162101283955559365140347873249911169651288735005160664603466126729796156797578369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2877148352087392205337236236387807415381777673641214576310196696620492220812721691022105039917190431772463289565325841817711212403125225361 : Int) * 1645986960560202587173633936686736885287940071705537397736311162101283955559365140347873249911169651288735005160664603466126729796156797578369140625 = (2877148352087392205337236236387807415381777673641214576310196696620492220812721691022105039917190431772463289565325841817711212403125225361 : Int) * 1645986960560202587173633936686736885287940071705537397736311162101283955559365140347873249911169651288735005160664603466126729796156797578369140625 := rfl
  have hBridge19 : (q11EdgeS000G000082P04LogP5 * (q11EdgeS000G000082P04LogY ^ 2)) = q11EdgeS000G000082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P04LogY ^ 2) 5 q11EdgeS000G000082P04LogP5 q11EdgeS000G000082P04LogP6 q11EdgeS000G000082P04LogP5_exact hBridge19
def q11EdgeS000G000082P04LogPositive : QI := ⟨((1109729358397 : Rat) / 1099511627776), ((1109729359883 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G000082P04LogPositive_exact : logPos q11EdgeS000G000082P04LogArgument q11EdgeS000G000082P04LogK = q11EdgeS000G000082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G000082P04LogArgument q11EdgeS000G000082P04LogK q11EdgeS000G000082P04LogDown q11EdgeS000G000082P04LogUp q11EdgeS000G000082P04LogY q11EdgeS000G000082P04LogH0 q11EdgeS000G000082P04LogP6 q11EdgeS000G000082P04LogPositive
    q11EdgeS000G000082P04LogDown_exact q11EdgeS000G000082P04LogUp_exact q11EdgeS000G000082P04LogY_exact q11EdgeS000G000082P04LogH0_exact q11EdgeS000G000082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P04LogDown = N3.frac (754171651659) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G000082P04LogUp = N3.frac (188542912915) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G000082P04LogY = N3.frac (-345339976117) (1853683279435) := rfl
  have hBridge7 : q11EdgeS000G000082P04LogH0 = N3.frac (335884677123684925411720878195743599754174403294826781987796919302407906846057481280851536327526180555535524921240767926787612) (331962143329696828248528650399096658757160243739073766344925108061927497663471553482688022979827791216522685623675296455078125) := rfl
  have hBridge8 : q11EdgeS000G000082P04LogP6 = N3.frac (2877148352087392205337236236387807415381777673641214576310196696620492220812721691022105039917190431772463289565325841817711212403125225361) (1645986960560202587173633936686736885287940071705537397736311162101283955559365140347873249911169651288735005160664603466126729796156797578369140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (754171651659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754171651658 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G000082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1853683279435 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1853683279434 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-345339976117 : Int) * 1 < (0 : Int) * 1853683279435 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345339976116 rfl
  have hBridge16 : q11EdgeS000G000082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G000082P04LogY) = N3.frac (345339976117) (1853683279435) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-345339976117) (1853683279435))
  have hInt18 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (331962143329696828248528650399096658757160243739073766344925108061927497663471553482688022979827791216522685623675296455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (615352674495663927012050535885352115966523911902050185647637707681705520936027249266623129936243820873796260043967951810445048909130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-345339976117 : Int) * (335884677123684925411720878195743599754174403294826781987796919302407906846057481280851536327526180555535524921240767926787612 : Int) * (615352674495663927012050535885352115966523911902050185647637707681705520936027249266623129936243820873796260043967951810445048909130859375 : Int) = (-115994406375959608396716614467988360790162195504888207001317753897339722850809451381138444124770649082740867968446345101843573532611462604 : Int) * 1853683279435 * 331962143329696828248528650399096658757160243739073766344925108061927497663471553482688022979827791216522685623675296455078125 := rfl
  have hBridge22 : (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogH0) = N3.frac (-115994406375959608396716614467988360790162195504888207001317753897339722850809451381138444124770649082740867968446345101843573532611462604) (615352674495663927012050535885352115966523911902050185647637707681705520936027249266623129936243820873796260043967951810445048909130859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (615352674495663927012050535885352115966523911902050185647637707681705520936027249266623129936243820873796260043967951810445048909130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (615352674495663927012050535885352115966523911902050185647637707681705520936027249266623129936243820873796260043967951810445048909130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-115994406375959608396716614467988360790162195504888207001317753897339722850809451381138444124770649082740867968446345101843573532611462604 : Int) * (615352674495663927012050535885352115966523911902050185647637707681705520936027249266623129936243820873796260043967951810445048909130859375 : Int) = (-231988812751919216793433228935976721580324391009776414002635507794679445701618902762276888249541298165481735936892690203687147065222925208 : Int) * 1 * 615352674495663927012050535885352115966523911902050185647637707681705520936027249266623129936243820873796260043967951810445048909130859375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogH0)) = N3.frac (-231988812751919216793433228935976721580324391009776414002635507794679445701618902762276888249541298165481735936892690203687147065222925208) (615352674495663927012050535885352115966523911902050185647637707681705520936027249266623129936243820873796260043967951810445048909130859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1645986960560202587173633936686736885287940071705537397736311162101283955559365140347873249911169651288735005160664603466126729796156797578369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3051138506958484336539993223523679587789526156374869617084881220343503928365432773186664722623048281637547678438902411217213664425852061594538775012752685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345339976117 : Int) * (2877148352087392205337236236387807415381777673641214576310196696620492220812721691022105039917190431772463289565325841817711212403125225361 : Int) * (3051138506958484336539993223523679587789526156374869617084881220343503928365432773186664722623048281637547678438902411217213664425852061594538775012752685546875 : Int) = (993594343194925931287973121804952379177938600252260862209835601194493078148249599107341607804067875366043390396748881524651309958898379502327982703237 : Int) * 1853683279435 * 1645986960560202587173633936686736885287940071705537397736311162101283955559365140347873249911169651288735005160664603466126729796156797578369140625 := rfl
  have hBridge32 : ((-q11EdgeS000G000082P04LogY) * q11EdgeS000G000082P04LogP6) = N3.frac (993594343194925931287973121804952379177938600252260862209835601194493078148249599107341607804067875366043390396748881524651309958898379502327982703237) (3051138506958484336539993223523679587789526156374869617084881220343503928365432773186664722623048281637547678438902411217213664425852061594538775012752685546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1853683279435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-345339976117 : Int) * (-345339976117 : Int) * (3436141700456896293919225 : Int) = (119259699104490130397689 : Int) * 1853683279435 * 1853683279435 := rfl
  have hBridge37 : (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) = N3.frac (119259699104490130397689) (3436141700456896293919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G000082P04LogY ^ 2) = (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogY) := pow_two q11EdgeS000G000082P04LogY
  have hBridge39 : (q11EdgeS000G000082P04LogY ^ 2) = N3.frac (119259699104490130397689) (3436141700456896293919225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3436141700456896293919225 - (119259699104490130397689 : Int) * 1) * (3436141700456896293919225 : Int) = (3316882001352406163521536 : Int) * 1 * 3436141700456896293919225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G000082P04LogY ^ 2)) = N3.frac (3316882001352406163521536) (3436141700456896293919225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3051138506958484336539993223523679587789526156374869617084881220343503928365432773186664722623048281637547678438902411217213664425852061594538775012752685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3436141700456896293919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2945241285019817470826813260724572004254307961470731118567426541780112264899263063463881979336505823470653084735895342842686450212178275235823983001600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3316882001352406163521536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (993594343194925931287973121804952379177938600252260862209835601194493078148249599107341607804067875366043390396748881524651309958898379502327982703237 : Int) * 3436141700456896293919225 * (2945241285019817470826813260724572004254307961470731118567426541780112264899263063463881979336505823470653084735895342842686450212178275235823983001600000000000 : Int) = (993594343194925931287973121804952379177938600252260862209835601194493078148249599107341607804067875366043390396748881524651309958898379502327982703237 : Int) * 3051138506958484336539993223523679587789526156374869617084881220343503928365432773186664722623048281637547678438902411217213664425852061594538775012752685546875 * (3316882001352406163521536 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G000082P04LogY) * q11EdgeS000G000082P04LogP6) / ((1 : Rat) - (q11EdgeS000G000082P04LogY ^ 2))) = N3.frac (993594343194925931287973121804952379177938600252260862209835601194493078148249599107341607804067875366043390396748881524651309958898379502327982703237) (2945241285019817470826813260724572004254307961470731118567426541780112264899263063463881979336505823470653084735895342842686450212178275235823983001600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2945241285019817470826813260724572004254307961470731118567426541780112264899263063463881979336505823470653084735895342842686450212178275235823983001600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1472620642509908735413406630362286002127153980735365559283713270890056132449631531731940989668252911735326542367947671421343225106089137617911991500800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (993594343194925931287973121804952379177938600252260862209835601194493078148249599107341607804067875366043390396748881524651309958898379502327982703237 : Int) * (1472620642509908735413406630362286002127153980735365559283713270890056132449631531731940989668252911735326542367947671421343225106089137617911991500800000000000 : Int) = (993594343194925931287973121804952379177938600252260862209835601194493078148249599107341607804067875366043390396748881524651309958898379502327982703237 : Int) * 1 * 2945241285019817470826813260724572004254307961470731118567426541780112264899263063463881979336505823470653084735895342842686450212178275235823983001600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G000082P04LogY) * q11EdgeS000G000082P04LogP6) / ((1 : Rat) - (q11EdgeS000G000082P04LogY ^ 2)))) = N3.frac (993594343194925931287973121804952379177938600252260862209835601194493078148249599107341607804067875366043390396748881524651309958898379502327982703237) (1472620642509908735413406630362286002127153980735365559283713270890056132449631531731940989668252911735326542367947671421343225106089137617911991500800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G000082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G000082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G000082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G000082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((188542912915 : Int) * 1099511627776 - (754171651659 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G000082P04LogUp - q11EdgeS000G000082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (754171651659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (754171651659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (754171651659 : Int) = (1 : Int) * 1099511627776 * (754171651659 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G000082P04LogUp - q11EdgeS000G000082P04LogDown) / q11EdgeS000G000082P04LogDown) = N3.frac (1) (754171651659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (615352674495663927012050535885352115966523911902050185647637707681705520936027249266623129936243820873796260043967951810445048909130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1472620642509908735413406630362286002127153980735365559283713270890056132449631531731940989668252911735326542367947671421343225106089137617911991500800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (68035073683957783576099386322737613298274513909973888838907553115120593319172976766015673722673284522172086257399182419666056999901318157947534007336960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-231988812751919216793433228935976721580324391009776414002635507794679445701618902762276888249541298165481735936892690203687147065222925208 : Int) * 1472620642509908735413406630362286002127153980735365559283713270890056132449631531731940989668252911735326542367947671421343225106089137617911991500800000000000 - (993594343194925931287973121804952379177938600252260862209835601194493078148249599107341607804067875366043390396748881524651309958898379502327982703237 : Int) * 615352674495663927012050535885352115966523911902050185647637707681705520936027249266623129936243820873796260043967951810445048909130859375) * (68035073683957783576099386322737613298274513909973888838907553115120593319172976766015673722673284522172086257399182419666056999901318157947534007336960000000000 : Int) = (-25649317296969205851271426411390274148067945580601049099549423350891420110356068297163987886004367073677541308909983439436837248661898376858654564740731481732199 : Int) * 615352674495663927012050535885352115966523911902050185647637707681705520936027249266623129936243820873796260043967951810445048909130859375 * 1472620642509908735413406630362286002127153980735365559283713270890056132449631531731940989668252911735326542367947671421343225106089137617911991500800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P04LogY) * q11EdgeS000G000082P04LogP6) / ((1 : Rat) - (q11EdgeS000G000082P04LogY ^ 2))))) = N3.frac (-25649317296969205851271426411390274148067945580601049099549423350891420110356068297163987886004367073677541308909983439436837248661898376858654564740731481732199) (68035073683957783576099386322737613298274513909973888838907553115120593319172976766015673722673284522172086257399182419666056999901318157947534007336960000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G000082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (68035073683957783576099386322737613298274513909973888838907553115120593319172976766015673722673284522172086257399182419666056999901318157947534007336960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3322025082224501151176727847789922524329810249510443790962282866949247720662743006153109068489906470809183899287069454085256689448306550681031933952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-25649317296969205851271426411390274148067945580601049099549423350891420110356068297163987886004367073677541308909983439436837248661898376858654564740731481732199 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 68035073683957783576099386322737613298274513909973888838907553115120593319172976766015673722673284522172086257399182419666056999901318157947534007336960000000000) * (3322025082224501151176727847789922524329810249510443790962282866949247720662743006153109068489906470809183899287069454085256689448306550681031933952000000000000000000000 : Int) = (3352896567845592420347658888410693467189905868464362009382141866727851295042784909800803285884814855855123726537630033701023831302016289419619417694085917997766065955093 : Int) * 68035073683957783576099386322737613298274513909973888838907553115120593319172976766015673722673284522172086257399182419666056999901318157947534007336960000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P04LogY) * q11EdgeS000G000082P04LogP6) / ((1 : Rat) - (q11EdgeS000G000082P04LogY ^ 2))))) + ((q11EdgeS000G000082P04LogK : Rat) * L2.lo)) = N3.frac (3352896567845592420347658888410693467189905868464362009382141866727851295042784909800803285884814855855123726537630033701023831302016289419619417694085917997766065955093) (3322025082224501151176727847789922524329810249510443790962282866949247720662743006153109068489906470809183899287069454085256689448306550681031933952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (615352674495663927012050535885352115966523911902050185647637707681705520936027249266623129936243820873796260043967951810445048909130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1472620642509908735413406630362286002127153980735365559283713270890056132449631531731940989668252911735326542367947671421343225106089137617911991500800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (340175368419788917880496931613688066491372569549869444194537765575602966595864883830078368613366422610860431286995912098330284999506590789737670036684800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-231988812751919216793433228935976721580324391009776414002635507794679445701618902762276888249541298165481735936892690203687147065222925208 : Int) * 1472620642509908735413406630362286002127153980735365559283713270890056132449631531731940989668252911735326542367947671421343225106089137617911991500800000000000 + (993594343194925931287973121804952379177938600252260862209835601194493078148249599107341607804067875366043390396748881524651309958898379502327982703237 : Int) * 615352674495663927012050535885352115966523911902050185647637707681705520936027249266623129936243820873796260043967951810445048909130859375) * (340175368419788917880496931613688066491372569549869444194537765575602966595864883830078368613366422610860431286995912098330284999506590789737670036684800000000000 : Int) = (-128246586025805442700301351801907788466451728722797612181202598413513052799924539381328624642430012562908348125437870833886202978920586683282221493628129399765501 : Int) * 615352674495663927012050535885352115966523911902050185647637707681705520936027249266623129936243820873796260043967951810445048909130859375 * 1472620642509908735413406630362286002127153980735365559283713270890056132449631531731940989668252911735326542367947671421343225106089137617911991500800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P04LogY) * q11EdgeS000G000082P04LogP6) / ((1 : Rat) - (q11EdgeS000G000082P04LogY ^ 2))))) = N3.frac (-128246586025805442700301351801907788466451728722797612181202598413513052799924539381328624642430012562908348125437870833886202978920586683282221493628129399765501) (340175368419788917880496931613688066491372569549869444194537765575602966595864883830078368613366422610860431286995912098330284999506590789737670036684800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (340175368419788917880496931613688066491372569549869444194537765575602966595864883830078368613366422610860431286995912098330284999506590789737670036684800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (754171651659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (340175368419788917880496931613688066491372569549869444194537765575602966595864883830078368613366422610860431286995912098330284999506590789737670036684800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-128246586025805442700301351801907788466451728722797612181202598413513052799924539381328624642430012562908348125437870833886202978920586683282221493628129399765501 : Int) * 754171651659 + (1 : Int) * 340175368419788917880496931613688066491372569549869444194537765575602966595864883830078368613366422610860431286995912098330284999506590789737670036684800000000000) * (340175368419788917880496931613688066491372569549869444194537765575602966595864883830078368613366422610860431286995912098330284999506590789737670036684800000000000 : Int) = (-128246586025354384419773990119079212372665810985236759763936031466917668047429719850248453063760788229693060526379091172189186850903867241998835890760929399765501 : Int) * 340175368419788917880496931613688066491372569549869444194537765575602966595864883830078368613366422610860431286995912098330284999506590789737670036684800000000000 * 754171651659 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P04LogY) * q11EdgeS000G000082P04LogP6) / ((1 : Rat) - (q11EdgeS000G000082P04LogY ^ 2))))) + ((q11EdgeS000G000082P04LogUp - q11EdgeS000G000082P04LogDown) / q11EdgeS000G000082P04LogDown)) = N3.frac (-128246586025354384419773990119079212372665810985236759763936031466917668047429719850248453063760788229693060526379091172189186850903867241998835890760929399765501) (340175368419788917880496931613688066491372569549869444194537765575602966595864883830078368613366422610860431286995912098330284999506590789737670036684800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G000082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (340175368419788917880496931613688066491372569549869444194537765575602966595864883830078368613366422610860431286995912098330284999506590789737670036684800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3322025082224501151176727847789922524329810249510443790962282866949247720662743006153109068489906470809183899287069454085256689448306550681031933952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-128246586025354384419773990119079212372665810985236759763936031466917668047429719850248453063760788229693060526379091172189186850903867241998835890760929399765501 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 340175368419788917880496931613688066491372569549869444194537765575602966595864883830078368613366422610860431286995912098330284999506590789737670036684800000000000) * (3322025082224501151176727847789922524329810249510443790962282866949247720662743006153109068489906470809183899287069454085256689448306550681031933952000000000000000000000 : Int) = (3352896572332815514461560184062175266051574919060024722925050366987999453175008514944579577871658380331244847195809319542983990042051606475196541746251359310998188416747 : Int) * 340175368419788917880496931613688066491372569549869444194537765575602966595864883830078368613366422610860431286995912098330284999506590789737670036684800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P04LogY) * q11EdgeS000G000082P04LogP6) / ((1 : Rat) - (q11EdgeS000G000082P04LogY ^ 2))))) + ((q11EdgeS000G000082P04LogUp - q11EdgeS000G000082P04LogDown) / q11EdgeS000G000082P04LogDown)) + ((q11EdgeS000G000082P04LogK : Rat) * L2.hi)) = N3.frac (3352896572332815514461560184062175266051574919060024722925050366987999453175008514944579577871658380331244847195809319542983990042051606475196541746251359310998188416747) (3322025082224501151176727847789922524329810249510443790962282866949247720662743006153109068489906470809183899287069454085256689448306550681031933952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3322025082224501151176727847789922524329810249510443790962282866949247720662743006153109068489906470809183899287069454085256689448306550681031933952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109729358397 : Int) * 3322025082224501151176727847789922524329810249510443790962282866949247720662743006153109068489906470809183899287069454085256689448306550681031933952000000000000000000000 ≤ (3352896567845592420347658888410693467189905868464362009382141866727851295042784909800803285884814855855123726537630033701023831302016289419619417694085917997766065955093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 734111514763952141442918348083699341486346885786434745284642394481599898941807053516029080039635024246435871469493954126443465199540796820623511179021909940080547463168 rfl
  have hInt115 : (3352896567845592420347658888410693467189905868464362009382141866727851295042784909800803285884814855855123726537630033701023831302016289419619417694085917997766065955093 : Int) * 1099511627776 < ((1109729358397 : Int)+1) * 3322025082224501151176727847789922524329810249510443790962282866949247720662743006153109068489906470809183899287069454085256689448306550681031933952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2587913567460549009733809499706223182843463363724009045677640472467647821720935952637079988450271446562748027817575499958813224248765753860408422772978090059919452536831 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P04LogY) * q11EdgeS000G000082P04LogP6) / ((1 : Rat) - (q11EdgeS000G000082P04LogY ^ 2))))) + ((q11EdgeS000G000082P04LogK : Rat) * L2.lo))) = N3.frac (1109729358397) 1099511627776 := root129_rdn_cert (1109729358397 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3322025082224501151176727847789922524329810249510443790962282866949247720662743006153109068489906470809183899287069454085256689448306550681031933952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109729359883 : Int)-1) * 3322025082224501151176727847789922524329810249510443790962282866949247720662743006153109068489906470809183899287069454085256689448306550681031933952000000000000000000000 < (3352896572332815514461560184062175266051574919060024722925050366987999453175008514944579577871658380331244847195809319542983990042051606475196541746251359310998188416747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1280832814614600575558247432879112384355738935809930308757005785738162644813000234200851145473356890016352494710159456315844309970172161193307108424271965484642228764671 rfl
  have hInt119 : (3352896572332815514461560184062175266051574919060024722925050366987999453175008514944579577871658380331244847195809319542983990042051606475196541746251359310998188416747 : Int) * 1099511627776 ≤ (1109729359883 : Int) * 3322025082224501151176727847789922524329810249510443790962282866949247720662743006153109068489906470809183899287069454085256689448306550681031933952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2041192267609900575618480414910810139974071313700513482205277081211085075849742771952257923016549580792831404576909997769412379478134389487724825527728034515357771235328 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P04LogY) * q11EdgeS000G000082P04LogP6) / ((1 : Rat) - (q11EdgeS000G000082P04LogY ^ 2))))) + ((q11EdgeS000G000082P04LogUp - q11EdgeS000G000082P04LogDown) / q11EdgeS000G000082P04LogDown)) + ((q11EdgeS000G000082P04LogK : Rat) * L2.hi))) = N3.frac (1109729359883) 1099511627776 := root129_rup_cert (1109729359883 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G000082P04LogPositive.lo = N3.frac (1109729358397) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G000082P04LogPositive.hi = N3.frac (1109729359883) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109729358397 : Int) * 1099511627776 = (1109729358397 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P04LogY) * q11EdgeS000G000082P04LogP6) / ((1 : Rat) - (q11EdgeS000G000082P04LogY ^ 2))))) + ((q11EdgeS000G000082P04LogK : Rat) * L2.lo))) = q11EdgeS000G000082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109729359883 : Int) * 1099511627776 = (1109729359883 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G000082P04LogY * q11EdgeS000G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P04LogY) * q11EdgeS000G000082P04LogP6) / ((1 : Rat) - (q11EdgeS000G000082P04LogY ^ 2))))) + ((q11EdgeS000G000082P04LogUp - q11EdgeS000G000082P04LogDown) / q11EdgeS000G000082P04LogDown)) + ((q11EdgeS000G000082P04LogK : Rat) * L2.hi))) = q11EdgeS000G000082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G000082P04LogValue : QI := ⟨((1109729358397 : Rat) / 1099511627776), ((1109729359883 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G000082P04LogValue_exact : logI q11EdgeS000G000082P04LogArgument = q11EdgeS000G000082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G000082P04LogArgument q11EdgeS000G000082P04LogK q11EdgeS000G000082P04LogPositive q11EdgeS000G000082P04LogValue q11EdgeS000G000082P04LogK_exact q11EdgeS000G000082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P04LogArgument = N3.frac (109746451706265213823161169927544364092201) (40000011765474067164747918625830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40000011765474067164747918625830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000011765474067164747918625830024999999 rfl
  have hInt7 : (0 : Int) * 40000011765474067164747918625830025000000 < (109746451706265213823161169927544364092201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109746451706265213823161169927544364092200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G000082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082P04LogPositive.lo = N3.frac (1109729358397) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G000082P04LogPositive.hi = N3.frac (1109729359883) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G000082P04LogValue.lo = N3.frac (1109729358397) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G000082P04LogValue.hi = N3.frac (1109729359883) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1109729358397 : Int) * 1099511627776 = (1109729358397 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G000082P04LogPositive.lo = q11EdgeS000G000082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1109729359883 : Int) * 1099511627776 = (1109729359883 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G000082P04LogPositive.hi = q11EdgeS000G000082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G000082P04AtanMagnitude : Rat := ((331279973521802558899 : Rat) / 175640710000000000)
def q11EdgeS000G000082P04AtanReduced : Rat := ((175640710000000000 : Rat) / 331279973521802558899)
def q11EdgeS000G000082P04AtanRatio : Rat := ((175640710000000000 : Rat) / 331279973521802558899)
def q11EdgeS000G000082P04AtanDown : Rat := ((291474007 : Rat) / 549755813888)
def q11EdgeS000G000082P04AtanUp : Rat := ((582948015 : Rat) / 1099511627776)
def q11EdgeS000G000082P04AtanIndex : Nat := 0
theorem q11EdgeS000G000082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G000082P04AtanArgument = q11EdgeS000G000082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G000082P04AtanArgument = N3.frac (331279973521802558899) (175640710000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt5 : (0 : Int) * 175640710000000000 ≤ (331279973521802558899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331279973521802558899 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G000082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G000082P04AtanMagnitude = N3.frac (331279973521802558899) (175640710000000000) := rfl
  have hInt8 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (331279973521802558899 : Int) * 175640710000000000 = (331279973521802558899 : Int) * 175640710000000000 := rfl
  have hBridge11 : q11EdgeS000G000082P04AtanArgument = q11EdgeS000G000082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G000082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G000082P04AtanMagnitude = q11EdgeS000G000082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G000082P04AtanMagnitude = N3.frac (331279973521802558899) (175640710000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt5 : (1 : Int) * 175640710000000000 < (331279973521802558899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331104332811802558898 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G000082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (331279973521802558899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (331279973521802558899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 175640710000000000 * (331279973521802558899 : Int) = (175640710000000000 : Int) * 1 * (331279973521802558899 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G000082P04AtanMagnitude) = N3.frac (175640710000000000) (331279973521802558899) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G000082P04AtanReduced = N3.frac (175640710000000000) (331279973521802558899) := rfl
  have hInt14 : (331279973521802558899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (331279973521802558899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (175640710000000000 : Int) * 331279973521802558899 = (175640710000000000 : Int) * 331279973521802558899 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G000082P04AtanMagnitude) = q11EdgeS000G000082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G000082P04AtanIndex_exact : atIdx q11EdgeS000G000082P04AtanReduced = q11EdgeS000G000082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G000082P04AtanReduced = N3.frac (175640710000000000) (331279973521802558899) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (331279973521802558899 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331279973521802558898 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (175640710000000000 : Int) * 8 < (1 : Int) * 331279973521802558899 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329874847841802558898 rfl
  have hBridge13 : q11EdgeS000G000082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G000082P04AtanIndex]
theorem q11EdgeS000G000082P04AtanRatio_exact : (q11EdgeS000G000082P04AtanReduced - (q11EdgeS000G000082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G000082P04AtanReduced * ((q11EdgeS000G000082P04AtanIndex : Rat) / 4)) = q11EdgeS000G000082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G000082P04AtanReduced = N3.frac (175640710000000000) (331279973521802558899) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G000082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G000082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G000082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G000082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (331279973521802558899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (331279973521802558899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((175640710000000000 : Int) * 1 - (0 : Int) * 331279973521802558899) * (331279973521802558899 : Int) = (175640710000000000 : Int) * 331279973521802558899 * 1 := rfl
  have hBridge16 : (q11EdgeS000G000082P04AtanReduced - ((q11EdgeS000G000082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (175640710000000000) (331279973521802558899) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (331279973521802558899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175640710000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 331279973521802558899 * 1 := rfl
  have hBridge22 : (q11EdgeS000G000082P04AtanReduced * ((q11EdgeS000G000082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G000082P04AtanReduced * ((q11EdgeS000G000082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (331279973521802558899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (331279973521802558899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (175640710000000000 : Int) * 1 * (331279973521802558899 : Int) = (175640710000000000 : Int) * 331279973521802558899 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082P04AtanReduced - ((q11EdgeS000G000082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082P04AtanReduced * ((q11EdgeS000G000082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (175640710000000000) (331279973521802558899) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G000082P04AtanRatio = N3.frac (175640710000000000) (331279973521802558899) := rfl
  have hInt35 : (331279973521802558899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (331279973521802558899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (175640710000000000 : Int) * 331279973521802558899 = (175640710000000000 : Int) * 331279973521802558899 := rfl
  have hBridge38 : ((q11EdgeS000G000082P04AtanReduced - ((q11EdgeS000G000082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082P04AtanReduced * ((q11EdgeS000G000082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G000082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G000082P04AtanDown_exact : rdn q11EdgeS000G000082P04AtanRatio = q11EdgeS000G000082P04AtanDown := by
  have hBridge1 : q11EdgeS000G000082P04AtanRatio = N3.frac (175640710000000000) (331279973521802558899) := rfl
  have hInt2 : 0 < (331279973521802558899 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (582948014 : Int) * 331279973521802558899 ≤ (175640710000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313324973549709923414 rfl
  have hInt4 : (175640710000000000 : Int) * 1099511627776 < ((582948014 : Int)+1) * 331279973521802558899 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17954999972092635484 rfl
  have hBridge5 : (rdn q11EdgeS000G000082P04AtanRatio) = N3.frac (582948014) 1099511627776 := root129_rdn_cert (582948014 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082P04AtanDown = N3.frac (291474007) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (582948014 : Int) * 549755813888 = (291474007 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G000082P04AtanRatio) = q11EdgeS000G000082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G000082P04AtanUp_exact : rup q11EdgeS000G000082P04AtanRatio = q11EdgeS000G000082P04AtanUp := by
  have hBridge1 : q11EdgeS000G000082P04AtanRatio = N3.frac (175640710000000000) (331279973521802558899) := rfl
  have hInt2 : 0 < (331279973521802558899 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((582948015 : Int)-1) * 331279973521802558899 < (175640710000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313324973549709923413 rfl
  have hInt4 : (175640710000000000 : Int) * 1099511627776 ≤ (582948015 : Int) * 331279973521802558899 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17954999972092635485 rfl
  have hBridge5 : (rup q11EdgeS000G000082P04AtanRatio) = N3.frac (582948015) 1099511627776 := root129_rup_cert (582948015 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082P04AtanUp = N3.frac (582948015) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (582948015 : Int) * 1099511627776 = (582948015 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G000082P04AtanRatio) = q11EdgeS000G000082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G000082P04AtanH0 : Rat := ((794344370489395509816575658245668336773646098861053870118352099304004914797646170180837677068516706449814844855951048607 : Rat) / (315 * 2 ^ 390))
def q11EdgeS000G000082P04AtanH1 : Rat := ((876088284941177736314036759285182778122815874650617122619202918209133584706288485722923225874897 : Rat) / (315 * 2 ^ 312))
def q11EdgeS000G000082P04AtanH2 : Rat := ((1739239730177415888334035049909106206518091196512034950155317139009375167 : Rat) / (315 * 2 ^ 234))
def q11EdgeS000G000082P04AtanH3 : Rat := ((822094491261725529231129928000643538061065368765 : Rat) / (63 * 2 ^ 156))
def q11EdgeS000G000082P04AtanH4 : Rat := ((302231385393305401883413 : Rat) / (9 * 2 ^ 78))
def q11EdgeS000G000082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082P04AtanP1 : Rat := ((84957096756636049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G000082P04AtanP2 : Rat := ((7217708289316419476405518646330401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G000082P04AtanP3 : Rat := ((613195541496629106696177926020202275830758961225649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G000082P04AtanP4 : Rat := ((52095312949666954476406425002974732032112412987101392848423256820801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G000082P04AtanP5 : Rat := ((4425866542832090381134230684885545727292063844548097080373893925585274274499169655249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G000082P04AtanP6 : Rat := ((376008772111344188760459561574275501432305024386500416669266987492303545324898247959669378632295471201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G000082P04AtanH6_exact : hsum (-q11EdgeS000G000082P04AtanDown ^ 2) 6 0 = q11EdgeS000G000082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G000082P04AtanDown = N3.frac (291474007) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (291474007 : Int) * (291474007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84957096756636049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P04AtanDown ^ 2) = (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) := pow_two q11EdgeS000G000082P04AtanDown
  have hBridge8 : (q11EdgeS000G000082P04AtanDown ^ 2) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P04AtanDown ^ 2)) = N3.frac (-84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G000082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G000082P04AtanH5_exact : hsum (-q11EdgeS000G000082P04AtanDown ^ 2) 5 1 = q11EdgeS000G000082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G000082P04AtanDown = N3.frac (291474007) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (291474007 : Int) * (291474007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84957096756636049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P04AtanDown ^ 2) = (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) := pow_two q11EdgeS000G000082P04AtanDown
  have hBridge8 : (q11EdgeS000G000082P04AtanDown ^ 2) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P04AtanDown ^ 2)) = N3.frac (-84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-84957096756636049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P04AtanDown ^ 2)) * q11EdgeS000G000082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082P04AtanDown ^ 2)) * q11EdgeS000G000082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082P04AtanDown ^ 2)) * q11EdgeS000G000082P04AtanH6)) = q11EdgeS000G000082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P04AtanDown ^ 2) 5 0 q11EdgeS000G000082P04AtanH6 q11EdgeS000G000082P04AtanH5 q11EdgeS000G000082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c2c6cc9da49c31eb : q11EdgeS000G000082P04AtanH4 = N3.frac (302231385393305401883413) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G000082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P04AtanH4_exact : hsum (-q11EdgeS000G000082P04AtanDown ^ 2) 4 2 = q11EdgeS000G000082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G000082P04AtanDown = N3.frac (291474007) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (291474007 : Int) * (291474007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84957096756636049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P04AtanDown ^ 2) = (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) := pow_two q11EdgeS000G000082P04AtanDown
  have hBridge8 : (q11EdgeS000G000082P04AtanDown ^ 2) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P04AtanDown ^ 2)) = N3.frac (-84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P04AtanH4 = N3.frac (302231385393305401883413) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c2c6cc9da49c31eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-84957096756636049 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-7723372432421459 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P04AtanDown ^ 2)) * q11EdgeS000G000082P04AtanH5) = N3.frac (-7723372432421459) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-7723372432421459 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302231385393305401883413 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082P04AtanDown ^ 2)) * q11EdgeS000G000082P04AtanH5)) = N3.frac (302231385393305401883413) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302231385393305401883413 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302231385393305401883413 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082P04AtanDown ^ 2)) * q11EdgeS000G000082P04AtanH5)) = q11EdgeS000G000082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P04AtanDown ^ 2) 4 1 q11EdgeS000G000082P04AtanH5 q11EdgeS000G000082P04AtanH4 q11EdgeS000G000082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d0b4588e79d765fa : q11EdgeS000G000082P04AtanH3 = N3.frac (822094491261725529231129928000643538061065368765) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G000082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P04AtanH3_exact : hsum (-q11EdgeS000G000082P04AtanDown ^ 2) 3 3 = q11EdgeS000G000082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G000082P04AtanDown = N3.frac (291474007) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (291474007 : Int) * (291474007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84957096756636049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P04AtanDown ^ 2) = (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) := pow_two q11EdgeS000G000082P04AtanDown
  have hBridge8 : (q11EdgeS000G000082P04AtanDown ^ 2) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P04AtanDown ^ 2)) = N3.frac (-84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P04AtanH3 = N3.frac (822094491261725529231129928000643538061065368765) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0b4588e79d765fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P04AtanH4 = N3.frac (302231385393305401883413) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c2c6cc9da49c31eb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-84957096756636049 : Int) * (302231385393305401883413 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-25676701051751206112914609380070770955237 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P04AtanDown ^ 2)) * q11EdgeS000G000082P04AtanH4) = N3.frac (-25676701051751206112914609380070770955237) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-25676701051751206112914609380070770955237 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (822094491261725529231129928000643538061065368765 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082P04AtanDown ^ 2)) * q11EdgeS000G000082P04AtanH4)) = N3.frac (822094491261725529231129928000643538061065368765) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (822094491261725529231129928000643538061065368765 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (822094491261725529231129928000643538061065368765 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082P04AtanDown ^ 2)) * q11EdgeS000G000082P04AtanH4)) = q11EdgeS000G000082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P04AtanDown ^ 2) 3 2 q11EdgeS000G000082P04AtanH4 q11EdgeS000G000082P04AtanH3 q11EdgeS000G000082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4f7f4dd50c7e5cc1 : q11EdgeS000G000082P04AtanH2 = N3.frac (1739239730177415888334035049909106206518091196512034950155317139009375167) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G000082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P04AtanH2_exact : hsum (-q11EdgeS000G000082P04AtanDown ^ 2) 2 4 = q11EdgeS000G000082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G000082P04AtanDown = N3.frac (291474007) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (291474007 : Int) * (291474007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84957096756636049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P04AtanDown ^ 2) = (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) := pow_two q11EdgeS000G000082P04AtanDown
  have hBridge8 : (q11EdgeS000G000082P04AtanDown ^ 2) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P04AtanDown ^ 2)) = N3.frac (-84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P04AtanH2 = N3.frac (1739239730177415888334035049909106206518091196512034950155317139009375167) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4f7f4dd50c7e5cc1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P04AtanH3 = N3.frac (822094491261725529231129928000643538061065368765) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0b4588e79d765fa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-84957096756636049 : Int) * (822094491261725529231129928000643538061065368765 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-69842761237219904685476940841499917652894980492349127793077609485 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P04AtanDown ^ 2)) * q11EdgeS000G000082P04AtanH3) = N3.frac (-69842761237219904685476940841499917652894980492349127793077609485) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-69842761237219904685476940841499917652894980492349127793077609485 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1739239730177415888334035049909106206518091196512034950155317139009375167 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082P04AtanDown ^ 2)) * q11EdgeS000G000082P04AtanH3)) = N3.frac (1739239730177415888334035049909106206518091196512034950155317139009375167) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1739239730177415888334035049909106206518091196512034950155317139009375167 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1739239730177415888334035049909106206518091196512034950155317139009375167 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082P04AtanDown ^ 2)) * q11EdgeS000G000082P04AtanH3)) = q11EdgeS000G000082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P04AtanDown ^ 2) 2 3 q11EdgeS000G000082P04AtanH3 q11EdgeS000G000082P04AtanH2 q11EdgeS000G000082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5e77790c9b34057e : q11EdgeS000G000082P04AtanH1 = N3.frac (876088284941177736314036759285182778122815874650617122619202918209133584706288485722923225874897) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G000082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P04AtanH1_exact : hsum (-q11EdgeS000G000082P04AtanDown ^ 2) 1 5 = q11EdgeS000G000082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G000082P04AtanDown = N3.frac (291474007) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (291474007 : Int) * (291474007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84957096756636049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P04AtanDown ^ 2) = (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) := pow_two q11EdgeS000G000082P04AtanDown
  have hBridge8 : (q11EdgeS000G000082P04AtanDown ^ 2) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P04AtanDown ^ 2)) = N3.frac (-84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P04AtanH1 = N3.frac (876088284941177736314036759285182778122815874650617122619202918209133584706288485722923225874897) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5e77790c9b34057e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P04AtanH2 = N3.frac (1739239730177415888334035049909106206518091196512034950155317139009375167) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4f7f4dd50c7e5cc1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-84957096756636049 : Int) * (1739239730177415888334035049909106206518091196512034950155317139009375167 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-147760758039668296362385922581382199652097228740054388366249198724695927364872432317595183 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P04AtanDown ^ 2)) * q11EdgeS000G000082P04AtanH2) = N3.frac (-147760758039668296362385922581382199652097228740054388366249198724695927364872432317595183) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-147760758039668296362385922581382199652097228740054388366249198724695927364872432317595183 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (876088284941177736314036759285182778122815874650617122619202918209133584706288485722923225874897 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082P04AtanDown ^ 2)) * q11EdgeS000G000082P04AtanH2)) = N3.frac (876088284941177736314036759285182778122815874650617122619202918209133584706288485722923225874897) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (876088284941177736314036759285182778122815874650617122619202918209133584706288485722923225874897 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (876088284941177736314036759285182778122815874650617122619202918209133584706288485722923225874897 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082P04AtanDown ^ 2)) * q11EdgeS000G000082P04AtanH2)) = q11EdgeS000G000082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P04AtanDown ^ 2) 1 4 q11EdgeS000G000082P04AtanH2 q11EdgeS000G000082P04AtanH1 q11EdgeS000G000082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b944b71d0d6d3d94 : q11EdgeS000G000082P04AtanH0 = N3.frac (794344370489395509816575658245668336773646098861053870118352099304004914797646170180837677068516706449814844855951048607) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G000082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P04AtanH0_exact : hsum (-q11EdgeS000G000082P04AtanDown ^ 2) 0 6 = q11EdgeS000G000082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G000082P04AtanDown = N3.frac (291474007) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (291474007 : Int) * (291474007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84957096756636049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P04AtanDown ^ 2) = (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) := pow_two q11EdgeS000G000082P04AtanDown
  have hBridge8 : (q11EdgeS000G000082P04AtanDown ^ 2) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P04AtanDown ^ 2)) = N3.frac (-84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P04AtanH0 = N3.frac (794344370489395509816575658245668336773646098861053870118352099304004914797646170180837677068516706449814844855951048607) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b944b71d0d6d3d94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P04AtanH1 = N3.frac (876088284941177736314036759285182778122815874650617122619202918209133584706288485722923225874897) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5e77790c9b34057e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-84957096756636049 : Int) * (876088284941177736314036759285182778122815874650617122619202918209133584706288485722923225874897 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-74429917191102969790173226917536761444831529534707485495725588836115737595745273930629963192868846775428634361953 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P04AtanDown ^ 2)) * q11EdgeS000G000082P04AtanH1) = N3.frac (-74429917191102969790173226917536761444831529534707485495725588836115737595745273930629963192868846775428634361953) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-74429917191102969790173226917536761444831529534707485495725588836115737595745273930629963192868846775428634361953 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (794344370489395509816575658245668336773646098861053870118352099304004914797646170180837677068516706449814844855951048607 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082P04AtanDown ^ 2)) * q11EdgeS000G000082P04AtanH1)) = N3.frac (794344370489395509816575658245668336773646098861053870118352099304004914797646170180837677068516706449814844855951048607) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (794344370489395509816575658245668336773646098861053870118352099304004914797646170180837677068516706449814844855951048607 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (794344370489395509816575658245668336773646098861053870118352099304004914797646170180837677068516706449814844855951048607 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082P04AtanDown ^ 2)) * q11EdgeS000G000082P04AtanH1)) = q11EdgeS000G000082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P04AtanDown ^ 2) 0 5 q11EdgeS000G000082P04AtanH1 q11EdgeS000G000082P04AtanH0 q11EdgeS000G000082P04AtanH1_exact hBridge33
theorem q11EdgeS000G000082P04AtanP0_exact : (q11EdgeS000G000082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G000082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G000082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dddc963a9ac3a43b : q11EdgeS000G000082P04AtanP1 = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G000082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P04AtanP1_exact : (q11EdgeS000G000082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G000082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G000082P04AtanP1 = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dddc963a9ac3a43b
  have hBridge2 : q11EdgeS000G000082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082P04AtanDown = N3.frac (291474007) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (291474007 : Int) * (291474007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84957096756636049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P04AtanDown ^ 2) = (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) := pow_two q11EdgeS000G000082P04AtanDown
  have hBridge10 : (q11EdgeS000G000082P04AtanDown ^ 2) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (84957096756636049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84957096756636049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P04AtanP0 * (q11EdgeS000G000082P04AtanDown ^ 2)) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84957096756636049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (84957096756636049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P04AtanP0 * (q11EdgeS000G000082P04AtanDown ^ 2)) = q11EdgeS000G000082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P04AtanDown ^ 2) 0 q11EdgeS000G000082P04AtanP0 q11EdgeS000G000082P04AtanP1 q11EdgeS000G000082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0ad69530e3dd64ba : q11EdgeS000G000082P04AtanP2 = N3.frac (7217708289316419476405518646330401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G000082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P04AtanP2_exact : (q11EdgeS000G000082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G000082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G000082P04AtanP2 = N3.frac (7217708289316419476405518646330401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0ad69530e3dd64ba
  have hBridge2 : q11EdgeS000G000082P04AtanP1 = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dddc963a9ac3a43b
  have hBridge3 : q11EdgeS000G000082P04AtanDown = N3.frac (291474007) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (291474007 : Int) * (291474007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84957096756636049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P04AtanDown ^ 2) = (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) := pow_two q11EdgeS000G000082P04AtanDown
  have hBridge10 : (q11EdgeS000G000082P04AtanDown ^ 2) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84957096756636049 : Int) * (84957096756636049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7217708289316419476405518646330401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P04AtanP1 * (q11EdgeS000G000082P04AtanDown ^ 2)) = N3.frac (7217708289316419476405518646330401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7217708289316419476405518646330401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7217708289316419476405518646330401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P04AtanP1 * (q11EdgeS000G000082P04AtanDown ^ 2)) = q11EdgeS000G000082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P04AtanDown ^ 2) 1 q11EdgeS000G000082P04AtanP1 q11EdgeS000G000082P04AtanP2 q11EdgeS000G000082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f5bec17a249718b5 : q11EdgeS000G000082P04AtanP3 = N3.frac (613195541496629106696177926020202275830758961225649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G000082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P04AtanP3_exact : (q11EdgeS000G000082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G000082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G000082P04AtanP3 = N3.frac (613195541496629106696177926020202275830758961225649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f5bec17a249718b5
  have hBridge2 : q11EdgeS000G000082P04AtanP2 = N3.frac (7217708289316419476405518646330401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0ad69530e3dd64ba
  have hBridge3 : q11EdgeS000G000082P04AtanDown = N3.frac (291474007) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (291474007 : Int) * (291474007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84957096756636049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P04AtanDown ^ 2) = (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) := pow_two q11EdgeS000G000082P04AtanDown
  have hBridge10 : (q11EdgeS000G000082P04AtanDown ^ 2) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7217708289316419476405518646330401 : Int) * (84957096756636049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (613195541496629106696177926020202275830758961225649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P04AtanP2 * (q11EdgeS000G000082P04AtanDown ^ 2)) = N3.frac (613195541496629106696177926020202275830758961225649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (613195541496629106696177926020202275830758961225649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (613195541496629106696177926020202275830758961225649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P04AtanP2 * (q11EdgeS000G000082P04AtanDown ^ 2)) = q11EdgeS000G000082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P04AtanDown ^ 2) 2 q11EdgeS000G000082P04AtanP2 q11EdgeS000G000082P04AtanP3 q11EdgeS000G000082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9d1b11afd051e383 : q11EdgeS000G000082P04AtanP4 = N3.frac (52095312949666954476406425002974732032112412987101392848423256820801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G000082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P04AtanP4_exact : (q11EdgeS000G000082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G000082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G000082P04AtanP4 = N3.frac (52095312949666954476406425002974732032112412987101392848423256820801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9d1b11afd051e383
  have hBridge2 : q11EdgeS000G000082P04AtanP3 = N3.frac (613195541496629106696177926020202275830758961225649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f5bec17a249718b5
  have hBridge3 : q11EdgeS000G000082P04AtanDown = N3.frac (291474007) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (291474007 : Int) * (291474007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84957096756636049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P04AtanDown ^ 2) = (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) := pow_two q11EdgeS000G000082P04AtanDown
  have hBridge10 : (q11EdgeS000G000082P04AtanDown ^ 2) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (613195541496629106696177926020202275830758961225649 : Int) * (84957096756636049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (52095312949666954476406425002974732032112412987101392848423256820801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P04AtanP3 * (q11EdgeS000G000082P04AtanDown ^ 2)) = N3.frac (52095312949666954476406425002974732032112412987101392848423256820801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52095312949666954476406425002974732032112412987101392848423256820801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (52095312949666954476406425002974732032112412987101392848423256820801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P04AtanP3 * (q11EdgeS000G000082P04AtanDown ^ 2)) = q11EdgeS000G000082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P04AtanDown ^ 2) 3 q11EdgeS000G000082P04AtanP3 q11EdgeS000G000082P04AtanP4 q11EdgeS000G000082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f6a30fc38ba54a2a : q11EdgeS000G000082P04AtanP5 = N3.frac (4425866542832090381134230684885545727292063844548097080373893925585274274499169655249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G000082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P04AtanP5_exact : (q11EdgeS000G000082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G000082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G000082P04AtanP5 = N3.frac (4425866542832090381134230684885545727292063844548097080373893925585274274499169655249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f6a30fc38ba54a2a
  have hBridge2 : q11EdgeS000G000082P04AtanP4 = N3.frac (52095312949666954476406425002974732032112412987101392848423256820801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9d1b11afd051e383
  have hBridge3 : q11EdgeS000G000082P04AtanDown = N3.frac (291474007) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (291474007 : Int) * (291474007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84957096756636049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P04AtanDown ^ 2) = (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) := pow_two q11EdgeS000G000082P04AtanDown
  have hBridge10 : (q11EdgeS000G000082P04AtanDown ^ 2) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52095312949666954476406425002974732032112412987101392848423256820801 : Int) * (84957096756636049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4425866542832090381134230684885545727292063844548097080373893925585274274499169655249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P04AtanP4 * (q11EdgeS000G000082P04AtanDown ^ 2)) = N3.frac (4425866542832090381134230684885545727292063844548097080373893925585274274499169655249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4425866542832090381134230684885545727292063844548097080373893925585274274499169655249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4425866542832090381134230684885545727292063844548097080373893925585274274499169655249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P04AtanP4 * (q11EdgeS000G000082P04AtanDown ^ 2)) = q11EdgeS000G000082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P04AtanDown ^ 2) 4 q11EdgeS000G000082P04AtanP4 q11EdgeS000G000082P04AtanP5 q11EdgeS000G000082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_98cfcc909f7c5d41 : q11EdgeS000G000082P04AtanP6 = N3.frac (376008772111344188760459561574275501432305024386500416669266987492303545324898247959669378632295471201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G000082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P04AtanP6_exact : (q11EdgeS000G000082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G000082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G000082P04AtanP6 = N3.frac (376008772111344188760459561574275501432305024386500416669266987492303545324898247959669378632295471201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_98cfcc909f7c5d41
  have hBridge2 : q11EdgeS000G000082P04AtanP5 = N3.frac (4425866542832090381134230684885545727292063844548097080373893925585274274499169655249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f6a30fc38ba54a2a
  have hBridge3 : q11EdgeS000G000082P04AtanDown = N3.frac (291474007) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (291474007 : Int) * (291474007 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84957096756636049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P04AtanDown ^ 2) = (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanDown) := pow_two q11EdgeS000G000082P04AtanDown
  have hBridge10 : (q11EdgeS000G000082P04AtanDown ^ 2) = N3.frac (84957096756636049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4425866542832090381134230684885545727292063844548097080373893925585274274499169655249 : Int) * (84957096756636049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (376008772111344188760459561574275501432305024386500416669266987492303545324898247959669378632295471201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P04AtanP5 * (q11EdgeS000G000082P04AtanDown ^ 2)) = N3.frac (376008772111344188760459561574275501432305024386500416669266987492303545324898247959669378632295471201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (376008772111344188760459561574275501432305024386500416669266987492303545324898247959669378632295471201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (376008772111344188760459561574275501432305024386500416669266987492303545324898247959669378632295471201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P04AtanP5 * (q11EdgeS000G000082P04AtanDown ^ 2)) = q11EdgeS000G000082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P04AtanDown ^ 2) 5 q11EdgeS000G000082P04AtanP5 q11EdgeS000G000082P04AtanP6 q11EdgeS000G000082P04AtanP5_exact hBridge19
def q11EdgeS000G000082P04AtanSeries : QI := ⟨((909686327925366595791018618114671502949276885597008765908720618441492544865523581010832222148718605896116298224183059612496471651013528987403165592840723 : Rat) / (4095 * 2 ^ 507)), ((909686329485859798127931238660037793965339098323589534624232291832173478649031808565992259614133684705101902507325981264067930193997747702405957525837293 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS000G000082P04AtanShifted : QI := ⟨((909686327925366595791018618114671502949276885597008765908720618441492544865523581010832222148718605896116298224183059612496471651013528987403165592840723 : Rat) / (4095 * 2 ^ 507)), ((909686329485859798127931238660037793965339098323589534624232291832173478649031808565992259614133684705101902507325981264067930193997747702405957525837293 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS000G000082P04AtanPositive : QI := ⟨((51388395244954007950845185366617462174044618210794806929875278165870659653215024714807665908466859885772688113732201619670501446388111299855260610753567293827162130975111 : Rat) / (78105926513671875 * 2 ^ 507)), ((51388395244983771996768720040798820032777731113820860408628270550736617774210762138610261189897729677800105484762072082788341551069212024129246652354528082708734156371577 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS000G000082P04AtanValue : QI := ⟨((863262939109 : Rat) / 549755813888), ((431631469555 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_1360194bcb553914 : q11EdgeS000G000082P04AtanSeries.lo = N3.frac (909686327925366595791018618114671502949276885597008765908720618441492544865523581010832222148718605896116298224183059612496471651013528987403165592840723) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba932bbb8820e3b6 : q11EdgeS000G000082P04AtanSeries.hi = N3.frac (909686329485859798127931238660037793965339098323589534624232291832173478649031808565992259614133684705101902507325981264067930193997747702405957525837293) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P04AtanSeries_exact : atser q11EdgeS000G000082P04AtanRatio = q11EdgeS000G000082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G000082P04AtanRatio q11EdgeS000G000082P04AtanDown q11EdgeS000G000082P04AtanUp q11EdgeS000G000082P04AtanH0 q11EdgeS000G000082P04AtanP6 q11EdgeS000G000082P04AtanSeries
    q11EdgeS000G000082P04AtanDown_exact q11EdgeS000G000082P04AtanUp_exact q11EdgeS000G000082P04AtanH0_exact q11EdgeS000G000082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P04AtanDown = N3.frac (291474007) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G000082P04AtanUp = N3.frac (582948015) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G000082P04AtanH0 = N3.frac (794344370489395509816575658245668336773646098861053870118352099304004914797646170180837677068516706449814844855951048607) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b944b71d0d6d3d94
  have hBridge7 : q11EdgeS000G000082P04AtanP6 = N3.frac (376008772111344188760459561574275501432305024386500416669266987492303545324898247959669378632295471201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_98cfcc909f7c5d41
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (291474007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 291474007 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G000082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (291474007 : Int) * (794344370489395509816575658245668336773646098861053870118352099304004914797646170180837677068516706449814844855951048607 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (231530736604436660254045142127527540512440080434949507766253650621000223663763523390812672351732577975370277238247389933334058249 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanH0) = N3.frac (231530736604436660254045142127527540512440080434949507766253650621000223663763523390812672351732577975370277238247389933334058249) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (291474007 : Int) * (376008772111344188760459561574275501432305024386500416669266987492303545324898247959669378632295471201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (109596783474443340854175511573517308524408184704165993153760842597200596016154209200084408185155340598908572407 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanP6) = N3.frac (109596783474443340854175511573517308524408184704165993153760842597200596016154209200084408185155340598908572407) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (109596783474443340854175511573517308524408184704165993153760842597200596016154209200084408185155340598908572407 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (109596783474443340854175511573517308524408184704165993153760842597200596016154209200084408185155340598908572407 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanP6) / (13 : Rat)) = N3.frac (109596783474443340854175511573517308524408184704165993153760842597200596016154209200084408185155340598908572407) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((231530736604436660254045142127527540512440080434949507766253650621000223663763523390812672351732577975370277238247389933334058249 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (109596783474443340854175511573517308524408184704165993153760842597200596016154209200084408185155340598908572407 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (909686327925366595791018618114671502949276885597008765908720618441492544865523581010832222148718605896116298224183059612496471651013528987403165592840723 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanH0) - ((q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanP6) / (13 : Rat))) = N3.frac (909686327925366595791018618114671502949276885597008765908720618441492544865523581010832222148718605896116298224183059612496471651013528987403165592840723) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((231530736604436660254045142127527540512440080434949507766253650621000223663763523390812672351732577975370277238247389933334058249 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (109596783474443340854175511573517308524408184704165993153760842597200596016154209200084408185155340598908572407 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (909686327925366595791018618114671502949345931570597665213458749013783860769893958167195846724405475226952534599673236764292524828170176851980477993457133 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanH0) + ((q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanP6) / (13 : Rat))) = N3.frac (909686327925366595791018618114671502949345931570597665213458749013783860769893958167195846724405475226952534599673236764292524828170176851980477993457133) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((582948015 : Int) * 549755813888 - (291474007 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G000082P04AtanUp - q11EdgeS000G000082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((909686327925366595791018618114671502949345931570597665213458749013783860769893958167195846724405475226952534599673236764292524828170176851980477993457133 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (909686329485859798127931238660037793965339098323589534624232291832173478649031808565992259614133684705101902507325981264067930193997747702405957525837293 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanH0) + ((q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G000082P04AtanUp - q11EdgeS000G000082P04AtanDown)) = N3.frac (909686329485859798127931238660037793965339098323589534624232291832173478649031808565992259614133684705101902507325981264067930193997747702405957525837293) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G000082P04AtanSeries.lo = N3.frac (909686327925366595791018618114671502949276885597008765908720618441492544865523581010832222148718605896116298224183059612496471651013528987403165592840723) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1360194bcb553914
  have hBridge52 : q11EdgeS000G000082P04AtanSeries.hi = N3.frac (909686329485859798127931238660037793965339098323589534624232291832173478649031808565992259614133684705101902507325981264067930193997747702405957525837293) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba932bbb8820e3b6
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (909686327925366595791018618114671502949276885597008765908720618441492544865523581010832222148718605896116298224183059612496471651013528987403165592840723 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (909686327925366595791018618114671502949276885597008765908720618441492544865523581010832222148718605896116298224183059612496471651013528987403165592840723 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanH0) - ((q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanP6) / (13 : Rat))) = q11EdgeS000G000082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (909686329485859798127931238660037793965339098323589534624232291832173478649031808565992259614133684705101902507325981264067930193997747702405957525837293 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (909686329485859798127931238660037793965339098323589534624232291832173478649031808565992259614133684705101902507325981264067930193997747702405957525837293 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanH0) + ((q11EdgeS000G000082P04AtanDown * q11EdgeS000G000082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G000082P04AtanUp - q11EdgeS000G000082P04AtanDown)) = q11EdgeS000G000082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b8974e1b81580506 : q11EdgeS000G000082P04AtanShifted.lo = N3.frac (909686327925366595791018618114671502949276885597008765908720618441492544865523581010832222148718605896116298224183059612496471651013528987403165592840723) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f38b01e49b5bc088 : q11EdgeS000G000082P04AtanShifted.hi = N3.frac (909686329485859798127931238660037793965339098323589534624232291832173478649031808565992259614133684705101902507325981264067930193997747702405957525837293) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P04AtanShifted_exact : atanS q11EdgeS000G000082P04AtanReduced = q11EdgeS000G000082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G000082P04AtanReduced q11EdgeS000G000082P04AtanRatio q11EdgeS000G000082P04AtanIndex q11EdgeS000G000082P04AtanSeries q11EdgeS000G000082P04AtanShifted
    q11EdgeS000G000082P04AtanIndex_exact q11EdgeS000G000082P04AtanRatio_exact q11EdgeS000G000082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P04AtanSeries.lo = N3.frac (909686327925366595791018618114671502949276885597008765908720618441492544865523581010832222148718605896116298224183059612496471651013528987403165592840723) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1360194bcb553914
  have hBridge5 : q11EdgeS000G000082P04AtanSeries.hi = N3.frac (909686329485859798127931238660037793965339098323589534624232291832173478649031808565992259614133684705101902507325981264067930193997747702405957525837293) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba932bbb8820e3b6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (909686327925366595791018618114671502949276885597008765908720618441492544865523581010832222148718605896116298224183059612496471651013528987403165592840723 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (909686327925366595791018618114671502949276885597008765908720618441492544865523581010832222148718605896116298224183059612496471651013528987403165592840723 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G000082P04AtanSeries.lo) = N3.frac (909686327925366595791018618114671502949276885597008765908720618441492544865523581010832222148718605896116298224183059612496471651013528987403165592840723) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (909686329485859798127931238660037793965339098323589534624232291832173478649031808565992259614133684705101902507325981264067930193997747702405957525837293 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (909686329485859798127931238660037793965339098323589534624232291832173478649031808565992259614133684705101902507325981264067930193997747702405957525837293 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G000082P04AtanSeries.hi) = N3.frac (909686329485859798127931238660037793965339098323589534624232291832173478649031808565992259614133684705101902507325981264067930193997747702405957525837293) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G000082P04AtanShifted.lo = N3.frac (909686327925366595791018618114671502949276885597008765908720618441492544865523581010832222148718605896116298224183059612496471651013528987403165592840723) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8974e1b81580506
  have hBridge17 : q11EdgeS000G000082P04AtanShifted.hi = N3.frac (909686329485859798127931238660037793965339098323589534624232291832173478649031808565992259614133684705101902507325981264067930193997747702405957525837293) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f38b01e49b5bc088
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (909686327925366595791018618114671502949276885597008765908720618441492544865523581010832222148718605896116298224183059612496471651013528987403165592840723 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (909686327925366595791018618114671502949276885597008765908720618441492544865523581010832222148718605896116298224183059612496471651013528987403165592840723 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G000082P04AtanSeries.lo) = q11EdgeS000G000082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (909686329485859798127931238660037793965339098323589534624232291832173478649031808565992259614133684705101902507325981264067930193997747702405957525837293 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (909686329485859798127931238660037793965339098323589534624232291832173478649031808565992259614133684705101902507325981264067930193997747702405957525837293 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G000082P04AtanSeries.hi) = q11EdgeS000G000082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G000082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fb1f6649891fc981 : q11EdgeS000G000082P04AtanPositive.lo = N3.frac (51388395244954007950845185366617462174044618210794806929875278165870659653215024714807665908466859885772688113732201619670501446388111299855260610753567293827162130975111) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c89d295c45fa44db : q11EdgeS000G000082P04AtanPositive.hi = N3.frac (51388395244983771996768720040798820032777731113820860408628270550736617774210762138610261189897729677800105484762072082788341551069212024129246652354528082708734156371577) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P04AtanPositive_exact : atanP q11EdgeS000G000082P04AtanMagnitude = q11EdgeS000G000082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G000082P04AtanMagnitude q11EdgeS000G000082P04AtanReduced q11EdgeS000G000082P04AtanShifted q11EdgeS000G000082P04AtanPositive
    q11EdgeS000G000082P04AtanReduced_exact q11EdgeS000G000082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P04AtanMagnitude = N3.frac (331279973521802558899) (175640710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt7 : (1 : Int) * 175640710000000000 < (331279973521802558899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331104332811802558898 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G000082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G000082P04AtanShifted.lo = N3.frac (909686327925366595791018618114671502949276885597008765908720618441492544865523581010832222148718605896116298224183059612496471651013528987403165592840723) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8974e1b81580506
  have hBridge24 : q11EdgeS000G000082P04AtanShifted.hi = N3.frac (909686329485859798127931238660037793965339098323589534624232291832173478649031808565992259614133684705101902507325981264067930193997747702405957525837293) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f38b01e49b5bc088
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (909686329485859798127931238660037793965339098323589534624232291832173478649031808565992259614133684705101902507325981264067930193997747702405957525837293 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (51388395244954007950845185366617462174044618210794806929875278165870659653215024714807665908466859885772688113732201619670501446388111299855260610753567293827162130975111 : Int) * 100000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082P04AtanShifted.hi) = N3.frac (51388395244954007950845185366617462174044618210794806929875278165870659653215024714807665908466859885772688113732201619670501446388111299855260610753567293827162130975111) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (909686327925366595791018618114671502949276885597008765908720618441492544865523581010832222148718605896116298224183059612496471651013528987403165592840723 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (51388395244983771996768720040798820032777731113820860408628270550736617774210762138610261189897729677800105484762072082788341551069212024129246652354528082708734156371577 : Int) * 200000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082P04AtanShifted.lo) = N3.frac (51388395244983771996768720040798820032777731113820860408628270550736617774210762138610261189897729677800105484762072082788341551069212024129246652354528082708734156371577) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G000082P04AtanPositive.lo = N3.frac (51388395244954007950845185366617462174044618210794806929875278165870659653215024714807665908466859885772688113732201619670501446388111299855260610753567293827162130975111) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb1f6649891fc981
  have hBridge46 : q11EdgeS000G000082P04AtanPositive.hi = N3.frac (51388395244983771996768720040798820032777731113820860408628270550736617774210762138610261189897729677800105484762072082788341551069212024129246652354528082708734156371577) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c89d295c45fa44db
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (51388395244954007950845185366617462174044618210794806929875278165870659653215024714807665908466859885772688113732201619670501446388111299855260610753567293827162130975111 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (51388395244954007950845185366617462174044618210794806929875278165870659653215024714807665908466859885772688113732201619670501446388111299855260610753567293827162130975111 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082P04AtanShifted.hi) = q11EdgeS000G000082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (51388395244983771996768720040798820032777731113820860408628270550736617774210762138610261189897729677800105484762072082788341551069212024129246652354528082708734156371577 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (51388395244983771996768720040798820032777731113820860408628270550736617774210762138610261189897729677800105484762072082788341551069212024129246652354528082708734156371577 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082P04AtanShifted.lo) = q11EdgeS000G000082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G000082P04AtanValue_exact : atanI q11EdgeS000G000082P04AtanArgument = q11EdgeS000G000082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G000082P04AtanArgument q11EdgeS000G000082P04AtanMagnitude q11EdgeS000G000082P04AtanPositive q11EdgeS000G000082P04AtanValue
    q11EdgeS000G000082P04AtanMagnitude_exact q11EdgeS000G000082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P04AtanArgument = N3.frac (331279973521802558899) (175640710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt7 : (0 : Int) * 175640710000000000 ≤ (331279973521802558899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331279973521802558899 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G000082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082P04AtanPositive.lo = N3.frac (51388395244954007950845185366617462174044618210794806929875278165870659653215024714807665908466859885772688113732201619670501446388111299855260610753567293827162130975111) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb1f6649891fc981
  have hBridge10 : q11EdgeS000G000082P04AtanPositive.hi = N3.frac (51388395244983771996768720040798820032777731113820860408628270550736617774210762138610261189897729677800105484762072082788341551069212024129246652354528082708734156371577) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c89d295c45fa44db
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1726525878218 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (51388395244954007950845185366617462174044618210794806929875278165870659653215024714807665908466859885772688113732201619670501446388111299855260610753567293827162130975111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14417080037266766533652856047754751491061314691910798169137041081907742728929092750263864179973071973439796399589606629143563190823504780717437581640711431109205752283136 rfl
  have hInt13 : (51388395244954007950845185366617462174044618210794806929875278165870659653215024714807665908466859885772688113732201619670501446388111299855260610753567293827162130975111 : Int) * 1099511627776 < ((1726525878218 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18308834365405843226366704031612969525362389357274627399549673157236954283466274198581328759662127058622901284742323279993997027817610171805463591402488568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS000G000082P04AtanPositive.lo) = N3.frac (1726525878218) 1099511627776 := root129_rdn_cert (1726525878218 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1726525878220 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (51388395244983771996768720040798820032777731113820860408628270550736617774210762138610261189897729677800105484762072082788341551069212024129246652354528082708734156371577 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14417080217179383610355875458001855632402507203655460315352208028632662519206031380811142687910133783768517136377022323217297702085338240769786437323851564562749170122751 rfl
  have hInt17 : (51388395244983771996768720040798820032777731113820860408628270550736617774210762138610261189897729677800105484762072082788341551069212024129246652354528082708734156371577 : Int) * 1099511627776 ≤ (1726525878220 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18308834185493226149663684621365865384021196845529965253334506210512034493189335568034050251725065248294180547954907585920262516555776711753114735719348435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS000G000082P04AtanPositive.hi) = N3.frac (1726525878220) 1099511627776 := root129_rup_cert (1726525878220 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G000082P04AtanValue.lo = N3.frac (863262939109) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G000082P04AtanValue.hi = N3.frac (431631469555) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726525878218 : Int) * 549755813888 = (863262939109 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G000082P04AtanPositive.lo) = q11EdgeS000G000082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726525878220 : Int) * 274877906944 = (431631469555 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G000082P04AtanPositive.hi) = q11EdgeS000G000082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G000082P04 : EV := ⟨⟨((-900636759907 : Rat) / 1099511627776), ((-225159189669 : Rat) / 274877906944)⟩, ⟨((1109729358397 : Rat) / 2199023255552), ((1109729359883 : Rat) / 2199023255552)⟩, ⟨((863262939109 : Rat) / 549755813888), ((431631469555 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G000082P04AtU_exact : edge q11EdgeS000G000082P04U q11EdgeS000G000082Y = q11EdgeS000G000082P04 := by
  refine q11Edge082_exact q11EdgeS000G000082P04U q11EdgeS000G000082Y q11EdgeS000G000082P04LogArgument q11EdgeS000G000082P04AtanArgument q11EdgeS000G000082P04LogValue q11EdgeS000G000082P04AtanValue q11EdgeS000G000082P04
    q11EdgeS000G000082P04LogArgument_exact q11EdgeS000G000082P04AtanArgument_exact q11EdgeS000G000082P04LogValue_exact q11EdgeS000G000082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P04U = N3.frac (331279973521802558899) (200000029413683005000) := rfl
  have hBridge5 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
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
  have hInt17 : 0 < (200000029413683005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200000029413683004999 rfl
  have hInt18 : (0 : Int) * 200000029413683005000 ≤ (331279973521802558899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331279973521802558899 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G000082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40000005882736601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000005882736600 rfl
  have hInt22 : (0 : Int) * 40000005882736601 ≤ (35128142000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35128142000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G000082P04LogValue.lo = N3.frac (1109729358397) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G000082P04LogValue.hi = N3.frac (1109729359883) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1109729358397 : Int) * (2199023255552 : Int) = (1109729358397 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P04LogValue.lo) = N3.frac (1109729358397) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1109729359883 : Int) * (2199023255552 : Int) = (1109729359883 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P04LogValue.hi) = N3.frac (1109729359883) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G000082P04AtanValue.lo = N3.frac (863262939109) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G000082P04AtanValue.hi = N3.frac (431631469555) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1109729358397 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089293897155 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1089293897155) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (87960943158354591885926858752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (331279973521802558899 : Int) * (-1089293897155 : Int) * (87960943158354591885926858752000 : Int) = (-72172250681393903948708627206469 : Int) * 200000029413683005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P04LogValue.lo) - (1 : Rat))) = N3.frac (-72172250681393903948708627206469) (87960943158354591885926858752000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171798717106161312277200896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35128142000000 : Int) * (863262939109 : Int) * (171798717106161312277200896 : Int) = (236912680534049261546875 : Int) * 40000005882736601 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G000082Y * q11EdgeS000G000082P04AtanValue.lo) = N3.frac (236912680534049261546875) (171798717106161312277200896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (87960943158354591885926858752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171798717106161312277200896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (87960943158354591885926858752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-72172250681393903948708627206469 : Int) * 171798717106161312277200896 + (236912680534049261546875 : Int) * 87960943158354591885926858752000) * (87960943158354591885926858752000 : Int) = (-72050951388960470726796627206469 : Int) * 87960943158354591885926858752000 * 171798717106161312277200896 := rfl
  have hBridge57 : ((q11EdgeS000G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P04AtanValue.lo)) = N3.frac (-72050951388960470726796627206469) (87960943158354591885926858752000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1109729359883 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089293895669 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1089293895669) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (331279973521802558899 : Int) * (-1089293895669 : Int) * (439804715791772959429634293760000 : Int) = (-360861252914687479090144533508431 : Int) * 200000029413683005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P04LogValue.hi) - (1 : Rat))) = N3.frac (-360861252914687479090144533508431) (439804715791772959429634293760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6607642965621588933738496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35128142000000 : Int) * (431631469555 : Int) * (6607642965621588933738496 : Int) = (9112026174397065390625 : Int) * 40000005882736601 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G000082Y * q11EdgeS000G000082P04AtanValue.hi) = N3.frac (9112026174397065390625) (6607642965621588933738496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6607642965621588933738496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-360861252914687479090144533508431 : Int) * 6607642965621588933738496 + (9112026174397065390625 : Int) * 439804715791772959429634293760000) * (439804715791772959429634293760000 : Int) = (-360254756452519610417744533508431 : Int) * 439804715791772959429634293760000 * 6607642965621588933738496 := rfl
  have hBridge77 : ((q11EdgeS000G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P04AtanValue.hi)) = N3.frac (-360254756452519610417744533508431) (439804715791772959429634293760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (87960943158354591885926858752000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-900636759907 : Int) * 87960943158354591885926858752000 ≤ (-72050951388960470726796627206469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18903568197121256096347828781056 rfl
  have hInt80 : (-72050951388960470726796627206469 : Int) * 1099511627776 < ((-900636759907 : Int)+1) * 87960943158354591885926858752000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69057374961233335789579029970943 rfl
  have hBridge81 : (rdn ((q11EdgeS000G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P04AtanValue.lo))) = N3.frac (-900636759907) 1099511627776 := root129_rdn_cert (-900636759907 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (439804715791772959429634293760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-900636758676 : Int)-1) * 439804715791772959429634293760000 < (-360254756452519610417744533508431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405317736825993599107701925740543 rfl
  have hInt84 : (-360254756452519610417744533508431 : Int) * 1099511627776 ≤ (-900636758676 : Int) * 439804715791772959429634293760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34486978965779360321932368019456 rfl
  have hBridge85 : (rup ((q11EdgeS000G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P04AtanValue.hi))) = N3.frac (-900636758676) 1099511627776 := root129_rup_cert (-900636758676 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G000082P04.g.lo = N3.frac (-900636759907) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-900636759907 : Int) * 1099511627776 = (-900636759907 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P04AtanValue.lo))) = q11EdgeS000G000082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G000082P04.g.hi = N3.frac (-225159189669) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-900636758676 : Int) * 274877906944 = (-225159189669 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P04AtanValue.hi))) = q11EdgeS000G000082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G000082P04.l.lo = N3.frac (1109729358397) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1109729358397 : Int) * 2199023255552 = (1109729358397 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P04LogValue.lo) = q11EdgeS000G000082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G000082P04.l.hi = N3.frac (1109729359883) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1109729359883 : Int) * 2199023255552 = (1109729359883 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P04LogValue.hi) = q11EdgeS000G000082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G000082P04.a.lo = N3.frac (863262939109) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (863262939109 : Int) * 549755813888 = (863262939109 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G000082P04AtanValue.lo = q11EdgeS000G000082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G000082P04.a.hi = N3.frac (431631469555) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (431631469555 : Int) * 274877906944 = (431631469555 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G000082P04AtanValue.hi = q11EdgeS000G000082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G000082P04_exact : edge (q11EdgeS000G000082X - pinnedEdge 4) q11EdgeS000G000082Y = q11EdgeS000G000082P04 := by
  rw [q11EdgeS000G000082P04U_exact]
  exact q11EdgeS000G000082P04AtU_exact

end Li2Lean.P0.Q11Data
end
