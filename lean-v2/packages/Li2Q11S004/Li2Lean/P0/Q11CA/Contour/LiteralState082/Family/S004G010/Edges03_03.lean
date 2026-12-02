/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G010.Coordinates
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
def q11EdgeS004G010082P03U : Rat := ((33240846475244663151 : Rat) / 21533471716660651250)
def q11EdgeS004G010082P03LogArgument : Rat := ((1310029087366178538686587751757457248801 : Rat) / 463690404172224214668466550074126562500)
def q11EdgeS004G010082P03AtanArgument : Rat := ((11080282158414887717 : Rat) / 4773482457812500000)
theorem q11EdgeS004G010082P03U_exact : q11EdgeS004G010082X - pinnedEdge 3 = q11EdgeS004G010082P03U := by
  have hBridge1 : q11EdgeS004G010082X = N3.frac (186797065192630280729) (86133886866642605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21533471716660651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186797065192630280729 : Int) * 32 - (20 : Int) * 86133886866642605000) * (21533471716660651250 : Int) = (33240846475244663151 : Int) * 86133886866642605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G010082X - pinnedEdge 3) = N3.frac (33240846475244663151) (21533471716660651250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G010082P03U = N3.frac (33240846475244663151) (21533471716660651250) := rfl
  have hInt9 : (21533471716660651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (21533471716660651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (33240846475244663151 : Int) * 21533471716660651250 = (33240846475244663151 : Int) * 21533471716660651250 := rfl
  have hBridge12 : (q11EdgeS004G010082X - pinnedEdge 3) = q11EdgeS004G010082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G010082P03LogArgument_exact : q11EdgeS004G010082P03U ^ 2 + q11EdgeS004G010082Y ^ 2 = q11EdgeS004G010082P03LogArgument := by
  have hBridge1 : q11EdgeS004G010082P03U = N3.frac (33240846475244663151) (21533471716660651250) := rfl
  have hInt2 : (21533471716660651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (21533471716660651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (463690404172224214668466550074126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33240846475244663151 : Int) * (33240846475244663151 : Int) * (463690404172224214668466550074126562500 : Int) = (1104953874390785546106021345507457248801 : Int) * 21533471716660651250 * 21533471716660651250 := rfl
  have hBridge6 : (q11EdgeS004G010082P03U * q11EdgeS004G010082P03U) = N3.frac (1104953874390785546106021345507457248801) (463690404172224214668466550074126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P03U ^ 2) = (q11EdgeS004G010082P03U * q11EdgeS004G010082P03U) := pow_two q11EdgeS004G010082P03U
  have hBridge8 : (q11EdgeS004G010082P03U ^ 2) = N3.frac (1104953874390785546106021345507457248801) (463690404172224214668466550074126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt10 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296761858670223497387818592047441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11456357898750000 : Int) * (11456357898750000 : Int) * (296761858670223497387818592047441 : Int) = (131248136304251515251562500000000 : Int) * 17226777373328521 * 17226777373328521 := rfl
  have hBridge14 : (q11EdgeS004G010082Y * q11EdgeS004G010082Y) = N3.frac (131248136304251515251562500000000) (296761858670223497387818592047441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G010082Y ^ 2) = (q11EdgeS004G010082Y * q11EdgeS004G010082Y) := pow_two q11EdgeS004G010082Y
  have hBridge16 : (q11EdgeS004G010082Y ^ 2) = N3.frac (131248136304251515251562500000000) (296761858670223497387818592047441) := hBridge15.trans hBridge14
  have hInt17 : (463690404172224214668466550074126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (296761858670223497387818592047441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (463690404172224214668466550074126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1104953874390785546106021345507457248801 : Int) * 296761858670223497387818592047441 + (131248136304251515251562500000000 : Int) * 463690404172224214668466550074126562500) * (463690404172224214668466550074126562500 : Int) = (1310029087366178538686587751757457248801 : Int) * 463690404172224214668466550074126562500 * 296761858670223497387818592047441 := rfl
  have hBridge21 : ((q11EdgeS004G010082P03U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = N3.frac (1310029087366178538686587751757457248801) (463690404172224214668466550074126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G010082P03LogArgument = N3.frac (1310029087366178538686587751757457248801) (463690404172224214668466550074126562500) := rfl
  have hInt23 : (463690404172224214668466550074126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (463690404172224214668466550074126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1310029087366178538686587751757457248801 : Int) * 463690404172224214668466550074126562500 = (1310029087366178538686587751757457248801 : Int) * 463690404172224214668466550074126562500 := rfl
  have hBridge26 : ((q11EdgeS004G010082P03U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = q11EdgeS004G010082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G010082P03AtanArgument_exact : q11EdgeS004G010082P03U / q11EdgeS004G010082Y = q11EdgeS004G010082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G010082P03U = N3.frac (33240846475244663151) (21533471716660651250) := rfl
  have hBridge2 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt3 : (21533471716660651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4773482457812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11456357898750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33240846475244663151 : Int) * 17226777373328521 * (4773482457812500000 : Int) = (11080282158414887717 : Int) * 21533471716660651250 * (11456357898750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G010082P03U / q11EdgeS004G010082Y) = N3.frac (11080282158414887717) (4773482457812500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G010082P03AtanArgument = N3.frac (11080282158414887717) (4773482457812500000) := rfl
  have hInt10 : (4773482457812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4773482457812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11080282158414887717 : Int) * 4773482457812500000 = (11080282158414887717 : Int) * 4773482457812500000 := rfl
  have hBridge13 : (q11EdgeS004G010082P03U / q11EdgeS004G010082Y) = q11EdgeS004G010082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G010082P03LogK : Int := 2
def q11EdgeS004G010082P03LogDown : Rat := ((194147889589 : Rat) / 274877906944)
def q11EdgeS004G010082P03LogUp : Rat := ((776591558357 : Rat) / 1099511627776)
def q11EdgeS004G010082P03LogY : Rat := ((-80730017355 : Rat) / 469025796533)
theorem q11EdgeS004G010082P03LogK_exact : logRed q11EdgeS004G010082P03LogArgument = q11EdgeS004G010082P03LogK := by
  have hBridge1 : q11EdgeS004G010082P03LogArgument = N3.frac (1310029087366178538686587751757457248801) (463690404172224214668466550074126562500) := rfl
  have hInt2 : (463690404172224214668466550074126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (182445665149624477240303015751634691201 : Int) * 1310029087366178538686587751757457248801 + (-515449804566378349235149076080066630184 : Int) * 463690404172224214668466550074126562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G010082P03LogArgument.num = (1310029087366178538686587751757457248801 : Int) ∧ q11EdgeS004G010082P03LogArgument.den = (463690404172224214668466550074126562500 : Nat) := N3.canonical hInt2 (182445665149624477240303015751634691201) (-515449804566378349235149076080066630184) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1310029087366178538686587751757457248801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1310029087366178538686587751757457248801 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1310029087366178538686587751757457248801 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 463690404172224214668466550074126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (463690404172224214668466550074126562500 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 463690404172224214668466550074126562500 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (463690404172224214668466550074126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (927380808344448429336933100148253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1310029087366178538686587751757457248801 : Int) * 1 * (927380808344448429336933100148253125000 : Int) = (1310029087366178538686587751757457248801 : Int) * 463690404172224214668466550074126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G010082P03LogArgument / pow2z (1 : Int)) = N3.frac (1310029087366178538686587751757457248801) (927380808344448429336933100148253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (927380808344448429336933100148253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 927380808344448429336933100148253124999 rfl
  have hInt41 : (4 : Int) * 927380808344448429336933100148253125000 < (1310029087366178538686587751757457248801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220564028720741898712030854679359246402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G010082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G010082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G010082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1310029087366178538686587751757457248801 : Int) - (Nat.log2 463690404172224214668466550074126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G010082P03LogArgument (1) he hBridge42
theorem q11EdgeS004G010082P03LogDown_exact : rdn (q11EdgeS004G010082P03LogArgument / pow2z q11EdgeS004G010082P03LogK) = q11EdgeS004G010082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G010082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G010082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P03LogArgument = N3.frac (1310029087366178538686587751757457248801) (463690404172224214668466550074126562500) := rfl
  have hInt10 : (463690404172224214668466550074126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1854761616688896858673866200296506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1310029087366178538686587751757457248801 : Int) * 1 * (1854761616688896858673866200296506250000 : Int) = (1310029087366178538686587751757457248801 : Int) * 463690404172224214668466550074126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P03LogArgument / pow2z q11EdgeS004G010082P03LogK) = N3.frac (1310029087366178538686587751757457248801) (1854761616688896858673866200296506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1854761616688896858673866200296506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (776591558356 : Int) * 1854761616688896858673866200296506250000 ≤ (1310029087366178538686587751757457248801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 570333319836239974205806426124409296576 rfl
  have hInt18 : (1310029087366178538686587751757457248801 : Int) * 1099511627776 < ((776591558356 : Int)+1) * 1854761616688896858673866200296506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1284428296852656884468059774172096953423 rfl
  have hBridge19 : (rdn (q11EdgeS004G010082P03LogArgument / pow2z q11EdgeS004G010082P03LogK)) = N3.frac (776591558356) 1099511627776 := root129_rdn_cert (776591558356 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082P03LogDown = N3.frac (194147889589) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (776591558356 : Int) * 274877906944 = (194147889589 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G010082P03LogArgument / pow2z q11EdgeS004G010082P03LogK)) = q11EdgeS004G010082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082P03LogUp_exact : rup (q11EdgeS004G010082P03LogArgument / pow2z q11EdgeS004G010082P03LogK) = q11EdgeS004G010082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G010082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G010082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P03LogArgument = N3.frac (1310029087366178538686587751757457248801) (463690404172224214668466550074126562500) := rfl
  have hInt10 : (463690404172224214668466550074126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1854761616688896858673866200296506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1310029087366178538686587751757457248801 : Int) * 1 * (1854761616688896858673866200296506250000 : Int) = (1310029087366178538686587751757457248801 : Int) * 463690404172224214668466550074126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P03LogArgument / pow2z q11EdgeS004G010082P03LogK) = N3.frac (1310029087366178538686587751757457248801) (1854761616688896858673866200296506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1854761616688896858673866200296506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((776591558357 : Int)-1) * 1854761616688896858673866200296506250000 < (1310029087366178538686587751757457248801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 570333319836239974205806426124409296575 rfl
  have hInt18 : (1310029087366178538686587751757457248801 : Int) * 1099511627776 ≤ (776591558357 : Int) * 1854761616688896858673866200296506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1284428296852656884468059774172096953424 rfl
  have hBridge19 : (rup (q11EdgeS004G010082P03LogArgument / pow2z q11EdgeS004G010082P03LogK)) = N3.frac (776591558357) 1099511627776 := root129_rup_cert (776591558357 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082P03LogUp = N3.frac (776591558357) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (776591558357 : Int) * 1099511627776 = (776591558357 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G010082P03LogArgument / pow2z q11EdgeS004G010082P03LogK)) = q11EdgeS004G010082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082P03LogY_exact : logCoordinate q11EdgeS004G010082P03LogDown = q11EdgeS004G010082P03LogY := by
  have hBridge1 : q11EdgeS004G010082P03LogDown = N3.frac (194147889589) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((194147889589 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-80730017355 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G010082P03LogDown - (1 : Rat)) = N3.frac (-80730017355) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((194147889589 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (469025796533 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G010082P03LogDown + (1 : Rat)) = N3.frac (469025796533) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-80730017355 : Int) * 274877906944 * (469025796533 : Int) = (-80730017355 : Int) * 274877906944 * (469025796533 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G010082P03LogDown - (1 : Rat)) / (q11EdgeS004G010082P03LogDown + (1 : Rat))) = N3.frac (-80730017355) (469025796533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G010082P03LogDown = ((q11EdgeS004G010082P03LogDown - (1 : Rat)) / (q11EdgeS004G010082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G010082P03LogDown = N3.frac (-80730017355) (469025796533) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G010082P03LogY = N3.frac (-80730017355) (469025796533) := rfl
  have hInt23 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-80730017355 : Int) * 469025796533 = (-80730017355 : Int) * 469025796533 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G010082P03LogDown = q11EdgeS004G010082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G010082P03LogH0 : Rat := ((5724069548922425523847387462537035338019285778451855245919660426562330402093888065871291752966674484562310340234779364 : Rat) / 5667088331054373208008163821426322028674567363288773560706667501326892406147919531233803029207165759419702928563753939)
def q11EdgeS004G010082P03LogH1 : Rat := ((26229069886343805688590316081488710082258107211631494051078416098332945275313676589962899964811 : Rat) / 77283677093506471470856481534700104383721331219659568274983579626017880474727297898100627053953)
def q11EdgeS004G010082P03LogH2 : Rat := ((119640962168737299464318478252195201495026710764701994297760569360058784 : Rat) / 585521797691256344638177028341545150850635393231450359291967334760073295)
def q11EdgeS004G010082P03LogH3 : Rat := ((77841705458065286240107337902144082714355541633 : Rat) / 532328359827081160360533400091290286751217647131)
def q11EdgeS004G010082P03LogH4 : Rat := ((2478493197266813673785204 : Rat) / 21778534583528096367188811)
def q11EdgeS004G010082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082P03LogP1 : Rat := ((6517335702138601196025 : Rat) / 219985197813415114820089)
def q11EdgeS004G010082P03LogP2 : Rat := ((42475664654370453850406476260639560475800625 : Rat) / 48393487257007378214593945462844571522837967921)
def q11EdgeS004G010082P03LogP3 : Rat := ((276828165723995227136250058092570068884653933059790034694442515625 : Rat) / 10645850867113751720694127788028093651829734422390006532581224268364969)
def q11EdgeS004G010082P03LogP4 : Rat := ((1804182087830535486755434370528756724563660339558817366628216054713531321836234750390625 : Rat) / 2341929608894135499116863076809094072233979733929077826514653928061147893173554481760625062241)
def q11EdgeS004G010082P03LogP5 : Rat := ((11758460334176910448829334381545471569095002596488908171738405561803294732993947215931680094180557960947265625 : Rat) / 515189848277670291637105801947847457152233396662615778246060681938808400558901775566709366291560523583609357142159449)
def q11EdgeS004G010082P03LogP6 : Rat := ((76633833338111765917941706041889457100075676299279061861394101110745319378862458246073585983859522628903045972778970007578369140625 : Rat) / 113334140684826619397761583761936220907435344182506991502214740426129188558412151956984540478740613227608028423302175390091409503868586370961)
theorem q11EdgeS004G010082P03LogH6_exact : hsum (q11EdgeS004G010082P03LogY ^ 2) 6 0 = q11EdgeS004G010082P03LogH6 := by
  have hBridge1 : q11EdgeS004G010082P03LogY = N3.frac (-80730017355) (469025796533) := rfl
  have hInt2 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-80730017355 : Int) * (-80730017355 : Int) * (219985197813415114820089 : Int) = (6517335702138601196025 : Int) * 469025796533 * 469025796533 := rfl
  have hBridge6 : (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) = N3.frac (6517335702138601196025) (219985197813415114820089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P03LogY ^ 2) = (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) := pow_two q11EdgeS004G010082P03LogY
  have hBridge8 : (q11EdgeS004G010082P03LogY ^ 2) = N3.frac (6517335702138601196025) (219985197813415114820089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G010082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G010082P03LogH5_exact : hsum (q11EdgeS004G010082P03LogY ^ 2) 5 1 = q11EdgeS004G010082P03LogH5 := by
  have hBridge1 : q11EdgeS004G010082P03LogY = N3.frac (-80730017355) (469025796533) := rfl
  have hInt2 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-80730017355 : Int) * (-80730017355 : Int) * (219985197813415114820089 : Int) = (6517335702138601196025 : Int) * 469025796533 * 469025796533 := rfl
  have hBridge6 : (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) = N3.frac (6517335702138601196025) (219985197813415114820089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P03LogY ^ 2) = (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) := pow_two q11EdgeS004G010082P03LogY
  have hBridge8 : (q11EdgeS004G010082P03LogY ^ 2) = N3.frac (6517335702138601196025) (219985197813415114820089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6517335702138601196025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 219985197813415114820089 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G010082P03LogY ^ 2) * q11EdgeS004G010082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082P03LogY ^ 2) * q11EdgeS004G010082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082P03LogY ^ 2) * q11EdgeS004G010082P03LogH6)) = q11EdgeS004G010082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P03LogY ^ 2) 5 0 q11EdgeS004G010082P03LogH6 q11EdgeS004G010082P03LogH5 q11EdgeS004G010082P03LogH6_exact hBridge32
theorem q11EdgeS004G010082P03LogH4_exact : hsum (q11EdgeS004G010082P03LogY ^ 2) 4 2 = q11EdgeS004G010082P03LogH4 := by
  have hBridge1 : q11EdgeS004G010082P03LogY = N3.frac (-80730017355) (469025796533) := rfl
  have hInt2 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-80730017355 : Int) * (-80730017355 : Int) * (219985197813415114820089 : Int) = (6517335702138601196025 : Int) * 469025796533 * 469025796533 := rfl
  have hBridge6 : (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) = N3.frac (6517335702138601196025) (219985197813415114820089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P03LogY ^ 2) = (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) := pow_two q11EdgeS004G010082P03LogY
  have hBridge8 : (q11EdgeS004G010082P03LogY ^ 2) = N3.frac (6517335702138601196025) (219985197813415114820089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P03LogH4 = N3.frac (2478493197266813673785204) (21778534583528096367188811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2419837175947566263020979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6517335702138601196025 : Int) * (1 : Int) * (2419837175947566263020979 : Int) = (6517335702138601196025 : Int) * 219985197813415114820089 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G010082P03LogY ^ 2) * q11EdgeS004G010082P03LogH5) = N3.frac (6517335702138601196025) (2419837175947566263020979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2419837175947566263020979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21778534583528096367188811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2419837175947566263020979 + (6517335702138601196025 : Int) * 9) * (21778534583528096367188811 : Int) = (2478493197266813673785204 : Int) * 9 * 2419837175947566263020979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082P03LogY ^ 2) * q11EdgeS004G010082P03LogH5)) = N3.frac (2478493197266813673785204) (21778534583528096367188811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21778534583528096367188811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21778534583528096367188811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2478493197266813673785204 : Int) * 21778534583528096367188811 = (2478493197266813673785204 : Int) * 21778534583528096367188811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082P03LogY ^ 2) * q11EdgeS004G010082P03LogH5)) = q11EdgeS004G010082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P03LogY ^ 2) 4 1 q11EdgeS004G010082P03LogH5 q11EdgeS004G010082P03LogH4 q11EdgeS004G010082P03LogH5_exact hBridge32
theorem q11EdgeS004G010082P03LogH3_exact : hsum (q11EdgeS004G010082P03LogY ^ 2) 3 3 = q11EdgeS004G010082P03LogH3 := by
  have hBridge1 : q11EdgeS004G010082P03LogY = N3.frac (-80730017355) (469025796533) := rfl
  have hInt2 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-80730017355 : Int) * (-80730017355 : Int) * (219985197813415114820089 : Int) = (6517335702138601196025 : Int) * 469025796533 * 469025796533 := rfl
  have hBridge6 : (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) = N3.frac (6517335702138601196025) (219985197813415114820089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P03LogY ^ 2) = (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) := pow_two q11EdgeS004G010082P03LogY
  have hBridge8 : (q11EdgeS004G010082P03LogY ^ 2) = N3.frac (6517335702138601196025) (219985197813415114820089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P03LogH3 = N3.frac (77841705458065286240107337902144082714355541633) (532328359827081160360533400091290286751217647131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P03LogH4 = N3.frac (2478493197266813673785204) (21778534583528096367188811) := rfl
  have hInt19 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21778534583528096367188811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (532328359827081160360533400091290286751217647131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6517335702138601196025 : Int) * (2478493197266813673785204 : Int) * (532328359827081160360533400091290286751217647131 : Int) = (1794796911339406188602566460531184607038734900 : Int) * 219985197813415114820089 * 21778534583528096367188811 := rfl
  have hBridge23 : ((q11EdgeS004G010082P03LogY ^ 2) * q11EdgeS004G010082P03LogH4) = N3.frac (1794796911339406188602566460531184607038734900) (532328359827081160360533400091290286751217647131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (532328359827081160360533400091290286751217647131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (532328359827081160360533400091290286751217647131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 532328359827081160360533400091290286751217647131 + (1794796911339406188602566460531184607038734900 : Int) * 7) * (532328359827081160360533400091290286751217647131 : Int) = (77841705458065286240107337902144082714355541633 : Int) * 7 * 532328359827081160360533400091290286751217647131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082P03LogY ^ 2) * q11EdgeS004G010082P03LogH4)) = N3.frac (77841705458065286240107337902144082714355541633) (532328359827081160360533400091290286751217647131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (532328359827081160360533400091290286751217647131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (532328359827081160360533400091290286751217647131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77841705458065286240107337902144082714355541633 : Int) * 532328359827081160360533400091290286751217647131 = (77841705458065286240107337902144082714355541633 : Int) * 532328359827081160360533400091290286751217647131 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082P03LogY ^ 2) * q11EdgeS004G010082P03LogH4)) = q11EdgeS004G010082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P03LogY ^ 2) 3 2 q11EdgeS004G010082P03LogH4 q11EdgeS004G010082P03LogH3 q11EdgeS004G010082P03LogH4_exact hBridge32
theorem q11EdgeS004G010082P03LogH2_exact : hsum (q11EdgeS004G010082P03LogY ^ 2) 2 4 = q11EdgeS004G010082P03LogH2 := by
  have hBridge1 : q11EdgeS004G010082P03LogY = N3.frac (-80730017355) (469025796533) := rfl
  have hInt2 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-80730017355 : Int) * (-80730017355 : Int) * (219985197813415114820089 : Int) = (6517335702138601196025 : Int) * 469025796533 * 469025796533 := rfl
  have hBridge6 : (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) = N3.frac (6517335702138601196025) (219985197813415114820089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P03LogY ^ 2) = (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) := pow_two q11EdgeS004G010082P03LogY
  have hBridge8 : (q11EdgeS004G010082P03LogY ^ 2) = N3.frac (6517335702138601196025) (219985197813415114820089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P03LogH2 = N3.frac (119640962168737299464318478252195201495026710764701994297760569360058784) (585521797691256344638177028341545150850635393231450359291967334760073295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P03LogH3 = N3.frac (77841705458065286240107337902144082714355541633) (532328359827081160360533400091290286751217647131) := rfl
  have hInt19 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (532328359827081160360533400091290286751217647131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117104359538251268927635405668309030170127078646290071858393466952014659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6517335702138601196025 : Int) * (77841705458065286240107337902144082714355541633 : Int) * (117104359538251268927635405668309030170127078646290071858393466952014659 : Int) = (507320526097206107336614516777234264979926423682384487873420481608825 : Int) * 219985197813415114820089 * 532328359827081160360533400091290286751217647131 := rfl
  have hBridge23 : ((q11EdgeS004G010082P03LogY ^ 2) * q11EdgeS004G010082P03LogH3) = N3.frac (507320526097206107336614516777234264979926423682384487873420481608825) (117104359538251268927635405668309030170127078646290071858393466952014659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117104359538251268927635405668309030170127078646290071858393466952014659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (585521797691256344638177028341545150850635393231450359291967334760073295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 117104359538251268927635405668309030170127078646290071858393466952014659 + (507320526097206107336614516777234264979926423682384487873420481608825 : Int) * 5) * (585521797691256344638177028341545150850635393231450359291967334760073295 : Int) = (119640962168737299464318478252195201495026710764701994297760569360058784 : Int) * 5 * 117104359538251268927635405668309030170127078646290071858393466952014659 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082P03LogY ^ 2) * q11EdgeS004G010082P03LogH3)) = N3.frac (119640962168737299464318478252195201495026710764701994297760569360058784) (585521797691256344638177028341545150850635393231450359291967334760073295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (585521797691256344638177028341545150850635393231450359291967334760073295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (585521797691256344638177028341545150850635393231450359291967334760073295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119640962168737299464318478252195201495026710764701994297760569360058784 : Int) * 585521797691256344638177028341545150850635393231450359291967334760073295 = (119640962168737299464318478252195201495026710764701994297760569360058784 : Int) * 585521797691256344638177028341545150850635393231450359291967334760073295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082P03LogY ^ 2) * q11EdgeS004G010082P03LogH3)) = q11EdgeS004G010082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P03LogY ^ 2) 2 3 q11EdgeS004G010082P03LogH3 q11EdgeS004G010082P03LogH2 q11EdgeS004G010082P03LogH3_exact hBridge32
theorem q11EdgeS004G010082P03LogH1_exact : hsum (q11EdgeS004G010082P03LogY ^ 2) 1 5 = q11EdgeS004G010082P03LogH1 := by
  have hBridge1 : q11EdgeS004G010082P03LogY = N3.frac (-80730017355) (469025796533) := rfl
  have hInt2 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-80730017355 : Int) * (-80730017355 : Int) * (219985197813415114820089 : Int) = (6517335702138601196025 : Int) * 469025796533 * 469025796533 := rfl
  have hBridge6 : (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) = N3.frac (6517335702138601196025) (219985197813415114820089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P03LogY ^ 2) = (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) := pow_two q11EdgeS004G010082P03LogY
  have hBridge8 : (q11EdgeS004G010082P03LogY ^ 2) = N3.frac (6517335702138601196025) (219985197813415114820089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P03LogH1 = N3.frac (26229069886343805688590316081488710082258107211631494051078416098332945275313676589962899964811) (77283677093506471470856481534700104383721331219659568274983579626017880474727297898100627053953) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P03LogH2 = N3.frac (119640962168737299464318478252195201495026710764701994297760569360058784) (585521797691256344638177028341545150850635393231450359291967334760073295) := rfl
  have hInt19 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (585521797691256344638177028341545150850635393231450359291967334760073295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25761225697835490490285493844900034794573777073219856091661193208672626824909099299366875684651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6517335702138601196025 : Int) * (119640962168737299464318478252195201495026710764701994297760569360058784 : Int) * (25761225697835490490285493844900034794573777073219856091661193208672626824909099299366875684651 : Int) = (155948062836105066101607412196225095894776712803879319805740963220106150134859096865341426720 : Int) * 219985197813415114820089 * 585521797691256344638177028341545150850635393231450359291967334760073295 := rfl
  have hBridge23 : ((q11EdgeS004G010082P03LogY ^ 2) * q11EdgeS004G010082P03LogH2) = N3.frac (155948062836105066101607412196225095894776712803879319805740963220106150134859096865341426720) (25761225697835490490285493844900034794573777073219856091661193208672626824909099299366875684651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25761225697835490490285493844900034794573777073219856091661193208672626824909099299366875684651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77283677093506471470856481534700104383721331219659568274983579626017880474727297898100627053953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25761225697835490490285493844900034794573777073219856091661193208672626824909099299366875684651 + (155948062836105066101607412196225095894776712803879319805740963220106150134859096865341426720 : Int) * 3) * (77283677093506471470856481534700104383721331219659568274983579626017880474727297898100627053953 : Int) = (26229069886343805688590316081488710082258107211631494051078416098332945275313676589962899964811 : Int) * 3 * 25761225697835490490285493844900034794573777073219856091661193208672626824909099299366875684651 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082P03LogY ^ 2) * q11EdgeS004G010082P03LogH2)) = N3.frac (26229069886343805688590316081488710082258107211631494051078416098332945275313676589962899964811) (77283677093506471470856481534700104383721331219659568274983579626017880474727297898100627053953) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77283677093506471470856481534700104383721331219659568274983579626017880474727297898100627053953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77283677093506471470856481534700104383721331219659568274983579626017880474727297898100627053953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26229069886343805688590316081488710082258107211631494051078416098332945275313676589962899964811 : Int) * 77283677093506471470856481534700104383721331219659568274983579626017880474727297898100627053953 = (26229069886343805688590316081488710082258107211631494051078416098332945275313676589962899964811 : Int) * 77283677093506471470856481534700104383721331219659568274983579626017880474727297898100627053953 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082P03LogY ^ 2) * q11EdgeS004G010082P03LogH2)) = q11EdgeS004G010082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P03LogY ^ 2) 1 4 q11EdgeS004G010082P03LogH2 q11EdgeS004G010082P03LogH1 q11EdgeS004G010082P03LogH2_exact hBridge32
theorem q11EdgeS004G010082P03LogH0_exact : hsum (q11EdgeS004G010082P03LogY ^ 2) 0 6 = q11EdgeS004G010082P03LogH0 := by
  have hBridge1 : q11EdgeS004G010082P03LogY = N3.frac (-80730017355) (469025796533) := rfl
  have hInt2 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-80730017355 : Int) * (-80730017355 : Int) * (219985197813415114820089 : Int) = (6517335702138601196025 : Int) * 469025796533 * 469025796533 := rfl
  have hBridge6 : (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) = N3.frac (6517335702138601196025) (219985197813415114820089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P03LogY ^ 2) = (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) := pow_two q11EdgeS004G010082P03LogY
  have hBridge8 : (q11EdgeS004G010082P03LogY ^ 2) = N3.frac (6517335702138601196025) (219985197813415114820089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P03LogH0 = N3.frac (5724069548922425523847387462537035338019285778451855245919660426562330402093888065871291752966674484562310340234779364) (5667088331054373208008163821426322028674567363288773560706667501326892406147919531233803029207165759419702928563753939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P03LogH1 = N3.frac (26229069886343805688590316081488710082258107211631494051078416098332945275313676589962899964811) (77283677093506471470856481534700104383721331219659568274983579626017880474727297898100627053953) := rfl
  have hInt19 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77283677093506471470856481534700104383721331219659568274983579626017880474727297898100627053953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5667088331054373208008163821426322028674567363288773560706667501326892406147919531233803029207165759419702928563753939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6517335702138601196025 : Int) * (26229069886343805688590316081488710082258107211631494051078416098332945275313676589962899964811 : Int) * (5667088331054373208008163821426322028674567363288773560706667501326892406147919531233803029207165759419702928563753939 : Int) = (56981217868052315839223641110713309344718415163081685212992925235437995945968534637488723759508725142607411671025425 : Int) * 219985197813415114820089 * 77283677093506471470856481534700104383721331219659568274983579626017880474727297898100627053953 := rfl
  have hBridge23 : ((q11EdgeS004G010082P03LogY ^ 2) * q11EdgeS004G010082P03LogH1) = N3.frac (56981217868052315839223641110713309344718415163081685212992925235437995945968534637488723759508725142607411671025425) (5667088331054373208008163821426322028674567363288773560706667501326892406147919531233803029207165759419702928563753939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5667088331054373208008163821426322028674567363288773560706667501326892406147919531233803029207165759419702928563753939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5667088331054373208008163821426322028674567363288773560706667501326892406147919531233803029207165759419702928563753939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5667088331054373208008163821426322028674567363288773560706667501326892406147919531233803029207165759419702928563753939 + (56981217868052315839223641110713309344718415163081685212992925235437995945968534637488723759508725142607411671025425 : Int) * 1) * (5667088331054373208008163821426322028674567363288773560706667501326892406147919531233803029207165759419702928563753939 : Int) = (5724069548922425523847387462537035338019285778451855245919660426562330402093888065871291752966674484562310340234779364 : Int) * 1 * 5667088331054373208008163821426322028674567363288773560706667501326892406147919531233803029207165759419702928563753939 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082P03LogY ^ 2) * q11EdgeS004G010082P03LogH1)) = N3.frac (5724069548922425523847387462537035338019285778451855245919660426562330402093888065871291752966674484562310340234779364) (5667088331054373208008163821426322028674567363288773560706667501326892406147919531233803029207165759419702928563753939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5667088331054373208008163821426322028674567363288773560706667501326892406147919531233803029207165759419702928563753939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5667088331054373208008163821426322028674567363288773560706667501326892406147919531233803029207165759419702928563753939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5724069548922425523847387462537035338019285778451855245919660426562330402093888065871291752966674484562310340234779364 : Int) * 5667088331054373208008163821426322028674567363288773560706667501326892406147919531233803029207165759419702928563753939 = (5724069548922425523847387462537035338019285778451855245919660426562330402093888065871291752966674484562310340234779364 : Int) * 5667088331054373208008163821426322028674567363288773560706667501326892406147919531233803029207165759419702928563753939 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082P03LogY ^ 2) * q11EdgeS004G010082P03LogH1)) = q11EdgeS004G010082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P03LogY ^ 2) 0 5 q11EdgeS004G010082P03LogH1 q11EdgeS004G010082P03LogH0 q11EdgeS004G010082P03LogH1_exact hBridge32
theorem q11EdgeS004G010082P03LogP0_exact : (q11EdgeS004G010082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G010082P03LogP0 := by
  have hBridge1 : q11EdgeS004G010082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G010082P03LogP1_exact : (q11EdgeS004G010082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G010082P03LogP1 := by
  have hBridge1 : q11EdgeS004G010082P03LogP1 = N3.frac (6517335702138601196025) (219985197813415114820089) := rfl
  have hBridge2 : q11EdgeS004G010082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082P03LogY = N3.frac (-80730017355) (469025796533) := rfl
  have hInt4 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-80730017355 : Int) * (-80730017355 : Int) * (219985197813415114820089 : Int) = (6517335702138601196025 : Int) * 469025796533 * 469025796533 := rfl
  have hBridge8 : (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) = N3.frac (6517335702138601196025) (219985197813415114820089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P03LogY ^ 2) = (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) := pow_two q11EdgeS004G010082P03LogY
  have hBridge10 : (q11EdgeS004G010082P03LogY ^ 2) = N3.frac (6517335702138601196025) (219985197813415114820089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6517335702138601196025 : Int) * (219985197813415114820089 : Int) = (6517335702138601196025 : Int) * 1 * 219985197813415114820089 := rfl
  have hBridge15 : (q11EdgeS004G010082P03LogP0 * (q11EdgeS004G010082P03LogY ^ 2)) = N3.frac (6517335702138601196025) (219985197813415114820089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6517335702138601196025 : Int) * 219985197813415114820089 = (6517335702138601196025 : Int) * 219985197813415114820089 := rfl
  have hBridge19 : (q11EdgeS004G010082P03LogP0 * (q11EdgeS004G010082P03LogY ^ 2)) = q11EdgeS004G010082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P03LogY ^ 2) 0 q11EdgeS004G010082P03LogP0 q11EdgeS004G010082P03LogP1 q11EdgeS004G010082P03LogP0_exact hBridge19
theorem q11EdgeS004G010082P03LogP2_exact : (q11EdgeS004G010082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G010082P03LogP2 := by
  have hBridge1 : q11EdgeS004G010082P03LogP2 = N3.frac (42475664654370453850406476260639560475800625) (48393487257007378214593945462844571522837967921) := rfl
  have hBridge2 : q11EdgeS004G010082P03LogP1 = N3.frac (6517335702138601196025) (219985197813415114820089) := rfl
  have hBridge3 : q11EdgeS004G010082P03LogY = N3.frac (-80730017355) (469025796533) := rfl
  have hInt4 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-80730017355 : Int) * (-80730017355 : Int) * (219985197813415114820089 : Int) = (6517335702138601196025 : Int) * 469025796533 * 469025796533 := rfl
  have hBridge8 : (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) = N3.frac (6517335702138601196025) (219985197813415114820089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P03LogY ^ 2) = (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) := pow_two q11EdgeS004G010082P03LogY
  have hBridge10 : (q11EdgeS004G010082P03LogY ^ 2) = N3.frac (6517335702138601196025) (219985197813415114820089) := hBridge9.trans hBridge8
  have hInt11 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48393487257007378214593945462844571522837967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6517335702138601196025 : Int) * (6517335702138601196025 : Int) * (48393487257007378214593945462844571522837967921 : Int) = (42475664654370453850406476260639560475800625 : Int) * 219985197813415114820089 * 219985197813415114820089 := rfl
  have hBridge15 : (q11EdgeS004G010082P03LogP1 * (q11EdgeS004G010082P03LogY ^ 2)) = N3.frac (42475664654370453850406476260639560475800625) (48393487257007378214593945462844571522837967921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48393487257007378214593945462844571522837967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48393487257007378214593945462844571522837967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42475664654370453850406476260639560475800625 : Int) * 48393487257007378214593945462844571522837967921 = (42475664654370453850406476260639560475800625 : Int) * 48393487257007378214593945462844571522837967921 := rfl
  have hBridge19 : (q11EdgeS004G010082P03LogP1 * (q11EdgeS004G010082P03LogY ^ 2)) = q11EdgeS004G010082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P03LogY ^ 2) 1 q11EdgeS004G010082P03LogP1 q11EdgeS004G010082P03LogP2 q11EdgeS004G010082P03LogP1_exact hBridge19
theorem q11EdgeS004G010082P03LogP3_exact : (q11EdgeS004G010082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G010082P03LogP3 := by
  have hBridge1 : q11EdgeS004G010082P03LogP3 = N3.frac (276828165723995227136250058092570068884653933059790034694442515625) (10645850867113751720694127788028093651829734422390006532581224268364969) := rfl
  have hBridge2 : q11EdgeS004G010082P03LogP2 = N3.frac (42475664654370453850406476260639560475800625) (48393487257007378214593945462844571522837967921) := rfl
  have hBridge3 : q11EdgeS004G010082P03LogY = N3.frac (-80730017355) (469025796533) := rfl
  have hInt4 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-80730017355 : Int) * (-80730017355 : Int) * (219985197813415114820089 : Int) = (6517335702138601196025 : Int) * 469025796533 * 469025796533 := rfl
  have hBridge8 : (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) = N3.frac (6517335702138601196025) (219985197813415114820089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P03LogY ^ 2) = (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) := pow_two q11EdgeS004G010082P03LogY
  have hBridge10 : (q11EdgeS004G010082P03LogY ^ 2) = N3.frac (6517335702138601196025) (219985197813415114820089) := hBridge9.trans hBridge8
  have hInt11 : (48393487257007378214593945462844571522837967921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10645850867113751720694127788028093651829734422390006532581224268364969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42475664654370453850406476260639560475800625 : Int) * (6517335702138601196025 : Int) * (10645850867113751720694127788028093651829734422390006532581224268364969 : Int) = (276828165723995227136250058092570068884653933059790034694442515625 : Int) * 48393487257007378214593945462844571522837967921 * 219985197813415114820089 := rfl
  have hBridge15 : (q11EdgeS004G010082P03LogP2 * (q11EdgeS004G010082P03LogY ^ 2)) = N3.frac (276828165723995227136250058092570068884653933059790034694442515625) (10645850867113751720694127788028093651829734422390006532581224268364969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10645850867113751720694127788028093651829734422390006532581224268364969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10645850867113751720694127788028093651829734422390006532581224268364969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (276828165723995227136250058092570068884653933059790034694442515625 : Int) * 10645850867113751720694127788028093651829734422390006532581224268364969 = (276828165723995227136250058092570068884653933059790034694442515625 : Int) * 10645850867113751720694127788028093651829734422390006532581224268364969 := rfl
  have hBridge19 : (q11EdgeS004G010082P03LogP2 * (q11EdgeS004G010082P03LogY ^ 2)) = q11EdgeS004G010082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P03LogY ^ 2) 2 q11EdgeS004G010082P03LogP2 q11EdgeS004G010082P03LogP3 q11EdgeS004G010082P03LogP2_exact hBridge19
theorem q11EdgeS004G010082P03LogP4_exact : (q11EdgeS004G010082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G010082P03LogP4 := by
  have hBridge1 : q11EdgeS004G010082P03LogP4 = N3.frac (1804182087830535486755434370528756724563660339558817366628216054713531321836234750390625) (2341929608894135499116863076809094072233979733929077826514653928061147893173554481760625062241) := rfl
  have hBridge2 : q11EdgeS004G010082P03LogP3 = N3.frac (276828165723995227136250058092570068884653933059790034694442515625) (10645850867113751720694127788028093651829734422390006532581224268364969) := rfl
  have hBridge3 : q11EdgeS004G010082P03LogY = N3.frac (-80730017355) (469025796533) := rfl
  have hInt4 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-80730017355 : Int) * (-80730017355 : Int) * (219985197813415114820089 : Int) = (6517335702138601196025 : Int) * 469025796533 * 469025796533 := rfl
  have hBridge8 : (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) = N3.frac (6517335702138601196025) (219985197813415114820089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P03LogY ^ 2) = (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) := pow_two q11EdgeS004G010082P03LogY
  have hBridge10 : (q11EdgeS004G010082P03LogY ^ 2) = N3.frac (6517335702138601196025) (219985197813415114820089) := hBridge9.trans hBridge8
  have hInt11 : (10645850867113751720694127788028093651829734422390006532581224268364969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2341929608894135499116863076809094072233979733929077826514653928061147893173554481760625062241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (276828165723995227136250058092570068884653933059790034694442515625 : Int) * (6517335702138601196025 : Int) * (2341929608894135499116863076809094072233979733929077826514653928061147893173554481760625062241 : Int) = (1804182087830535486755434370528756724563660339558817366628216054713531321836234750390625 : Int) * 10645850867113751720694127788028093651829734422390006532581224268364969 * 219985197813415114820089 := rfl
  have hBridge15 : (q11EdgeS004G010082P03LogP3 * (q11EdgeS004G010082P03LogY ^ 2)) = N3.frac (1804182087830535486755434370528756724563660339558817366628216054713531321836234750390625) (2341929608894135499116863076809094072233979733929077826514653928061147893173554481760625062241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2341929608894135499116863076809094072233979733929077826514653928061147893173554481760625062241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2341929608894135499116863076809094072233979733929077826514653928061147893173554481760625062241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1804182087830535486755434370528756724563660339558817366628216054713531321836234750390625 : Int) * 2341929608894135499116863076809094072233979733929077826514653928061147893173554481760625062241 = (1804182087830535486755434370528756724563660339558817366628216054713531321836234750390625 : Int) * 2341929608894135499116863076809094072233979733929077826514653928061147893173554481760625062241 := rfl
  have hBridge19 : (q11EdgeS004G010082P03LogP3 * (q11EdgeS004G010082P03LogY ^ 2)) = q11EdgeS004G010082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P03LogY ^ 2) 3 q11EdgeS004G010082P03LogP3 q11EdgeS004G010082P03LogP4 q11EdgeS004G010082P03LogP3_exact hBridge19
theorem q11EdgeS004G010082P03LogP5_exact : (q11EdgeS004G010082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G010082P03LogP5 := by
  have hBridge1 : q11EdgeS004G010082P03LogP5 = N3.frac (11758460334176910448829334381545471569095002596488908171738405561803294732993947215931680094180557960947265625) (515189848277670291637105801947847457152233396662615778246060681938808400558901775566709366291560523583609357142159449) := rfl
  have hBridge2 : q11EdgeS004G010082P03LogP4 = N3.frac (1804182087830535486755434370528756724563660339558817366628216054713531321836234750390625) (2341929608894135499116863076809094072233979733929077826514653928061147893173554481760625062241) := rfl
  have hBridge3 : q11EdgeS004G010082P03LogY = N3.frac (-80730017355) (469025796533) := rfl
  have hInt4 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-80730017355 : Int) * (-80730017355 : Int) * (219985197813415114820089 : Int) = (6517335702138601196025 : Int) * 469025796533 * 469025796533 := rfl
  have hBridge8 : (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) = N3.frac (6517335702138601196025) (219985197813415114820089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P03LogY ^ 2) = (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) := pow_two q11EdgeS004G010082P03LogY
  have hBridge10 : (q11EdgeS004G010082P03LogY ^ 2) = N3.frac (6517335702138601196025) (219985197813415114820089) := hBridge9.trans hBridge8
  have hInt11 : (2341929608894135499116863076809094072233979733929077826514653928061147893173554481760625062241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (515189848277670291637105801947847457152233396662615778246060681938808400558901775566709366291560523583609357142159449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1804182087830535486755434370528756724563660339558817366628216054713531321836234750390625 : Int) * (6517335702138601196025 : Int) * (515189848277670291637105801947847457152233396662615778246060681938808400558901775566709366291560523583609357142159449 : Int) = (11758460334176910448829334381545471569095002596488908171738405561803294732993947215931680094180557960947265625 : Int) * 2341929608894135499116863076809094072233979733929077826514653928061147893173554481760625062241 * 219985197813415114820089 := rfl
  have hBridge15 : (q11EdgeS004G010082P03LogP4 * (q11EdgeS004G010082P03LogY ^ 2)) = N3.frac (11758460334176910448829334381545471569095002596488908171738405561803294732993947215931680094180557960947265625) (515189848277670291637105801947847457152233396662615778246060681938808400558901775566709366291560523583609357142159449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (515189848277670291637105801947847457152233396662615778246060681938808400558901775566709366291560523583609357142159449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (515189848277670291637105801947847457152233396662615778246060681938808400558901775566709366291560523583609357142159449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11758460334176910448829334381545471569095002596488908171738405561803294732993947215931680094180557960947265625 : Int) * 515189848277670291637105801947847457152233396662615778246060681938808400558901775566709366291560523583609357142159449 = (11758460334176910448829334381545471569095002596488908171738405561803294732993947215931680094180557960947265625 : Int) * 515189848277670291637105801947847457152233396662615778246060681938808400558901775566709366291560523583609357142159449 := rfl
  have hBridge19 : (q11EdgeS004G010082P03LogP4 * (q11EdgeS004G010082P03LogY ^ 2)) = q11EdgeS004G010082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P03LogY ^ 2) 4 q11EdgeS004G010082P03LogP4 q11EdgeS004G010082P03LogP5 q11EdgeS004G010082P03LogP4_exact hBridge19
theorem q11EdgeS004G010082P03LogP6_exact : (q11EdgeS004G010082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G010082P03LogP6 := by
  have hBridge1 : q11EdgeS004G010082P03LogP6 = N3.frac (76633833338111765917941706041889457100075676299279061861394101110745319378862458246073585983859522628903045972778970007578369140625) (113334140684826619397761583761936220907435344182506991502214740426129188558412151956984540478740613227608028423302175390091409503868586370961) := rfl
  have hBridge2 : q11EdgeS004G010082P03LogP5 = N3.frac (11758460334176910448829334381545471569095002596488908171738405561803294732993947215931680094180557960947265625) (515189848277670291637105801947847457152233396662615778246060681938808400558901775566709366291560523583609357142159449) := rfl
  have hBridge3 : q11EdgeS004G010082P03LogY = N3.frac (-80730017355) (469025796533) := rfl
  have hInt4 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-80730017355 : Int) * (-80730017355 : Int) * (219985197813415114820089 : Int) = (6517335702138601196025 : Int) * 469025796533 * 469025796533 := rfl
  have hBridge8 : (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) = N3.frac (6517335702138601196025) (219985197813415114820089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P03LogY ^ 2) = (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) := pow_two q11EdgeS004G010082P03LogY
  have hBridge10 : (q11EdgeS004G010082P03LogY ^ 2) = N3.frac (6517335702138601196025) (219985197813415114820089) := hBridge9.trans hBridge8
  have hInt11 : (515189848277670291637105801947847457152233396662615778246060681938808400558901775566709366291560523583609357142159449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (113334140684826619397761583761936220907435344182506991502214740426129188558412151956984540478740613227608028423302175390091409503868586370961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11758460334176910448829334381545471569095002596488908171738405561803294732993947215931680094180557960947265625 : Int) * (6517335702138601196025 : Int) * (113334140684826619397761583761936220907435344182506991502214740426129188558412151956984540478740613227608028423302175390091409503868586370961 : Int) = (76633833338111765917941706041889457100075676299279061861394101110745319378862458246073585983859522628903045972778970007578369140625 : Int) * 515189848277670291637105801947847457152233396662615778246060681938808400558901775566709366291560523583609357142159449 * 219985197813415114820089 := rfl
  have hBridge15 : (q11EdgeS004G010082P03LogP5 * (q11EdgeS004G010082P03LogY ^ 2)) = N3.frac (76633833338111765917941706041889457100075676299279061861394101110745319378862458246073585983859522628903045972778970007578369140625) (113334140684826619397761583761936220907435344182506991502214740426129188558412151956984540478740613227608028423302175390091409503868586370961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (113334140684826619397761583761936220907435344182506991502214740426129188558412151956984540478740613227608028423302175390091409503868586370961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (113334140684826619397761583761936220907435344182506991502214740426129188558412151956984540478740613227608028423302175390091409503868586370961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76633833338111765917941706041889457100075676299279061861394101110745319378862458246073585983859522628903045972778970007578369140625 : Int) * 113334140684826619397761583761936220907435344182506991502214740426129188558412151956984540478740613227608028423302175390091409503868586370961 = (76633833338111765917941706041889457100075676299279061861394101110745319378862458246073585983859522628903045972778970007578369140625 : Int) * 113334140684826619397761583761936220907435344182506991502214740426129188558412151956984540478740613227608028423302175390091409503868586370961 := rfl
  have hBridge19 : (q11EdgeS004G010082P03LogP5 * (q11EdgeS004G010082P03LogY ^ 2)) = q11EdgeS004G010082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P03LogY ^ 2) 5 q11EdgeS004G010082P03LogP5 q11EdgeS004G010082P03LogP6 q11EdgeS004G010082P03LogP5_exact hBridge19
def q11EdgeS004G010082P03LogPositive : QI := ⟨((285484764413 : Rat) / 274877906944), ((570969529091 : Rat) / 549755813888)⟩
theorem q11EdgeS004G010082P03LogPositive_exact : logPos q11EdgeS004G010082P03LogArgument q11EdgeS004G010082P03LogK = q11EdgeS004G010082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G010082P03LogArgument q11EdgeS004G010082P03LogK q11EdgeS004G010082P03LogDown q11EdgeS004G010082P03LogUp q11EdgeS004G010082P03LogY q11EdgeS004G010082P03LogH0 q11EdgeS004G010082P03LogP6 q11EdgeS004G010082P03LogPositive
    q11EdgeS004G010082P03LogDown_exact q11EdgeS004G010082P03LogUp_exact q11EdgeS004G010082P03LogY_exact q11EdgeS004G010082P03LogH0_exact q11EdgeS004G010082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P03LogDown = N3.frac (194147889589) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G010082P03LogUp = N3.frac (776591558357) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G010082P03LogY = N3.frac (-80730017355) (469025796533) := rfl
  have hBridge7 : q11EdgeS004G010082P03LogH0 = N3.frac (5724069548922425523847387462537035338019285778451855245919660426562330402093888065871291752966674484562310340234779364) (5667088331054373208008163821426322028674567363288773560706667501326892406147919531233803029207165759419702928563753939) := rfl
  have hBridge8 : q11EdgeS004G010082P03LogP6 = N3.frac (76633833338111765917941706041889457100075676299279061861394101110745319378862458246073585983859522628903045972778970007578369140625) (113334140684826619397761583761936220907435344182506991502214740426129188558412151956984540478740613227608028423302175390091409503868586370961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (194147889589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194147889588 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G010082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (469025796533 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 469025796532 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-80730017355 : Int) * 1 < (0 : Int) * 469025796533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80730017354 rfl
  have hBridge16 : q11EdgeS004G010082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G010082P03LogY) = N3.frac (80730017355) (469025796533) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-80730017355) (469025796533))
  have hInt18 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5667088331054373208008163821426322028674567363288773560706667501326892406147919531233803029207165759419702928563753939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2658010618495646993619083530711233861671653423805682601807115355173830545207116904357722438028719183783190013923847488912091293487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-80730017355 : Int) * (5724069548922425523847387462537035338019285778451855245919660426562330402093888065871291752966674484562310340234779364 : Int) * (2658010618495646993619083530711233861671653423805682601807115355173830545207116904357722438028719183783190013923847488912091293487 : Int) = (-462104234025734434088894556222024275168545232219122959035041979172083636350283711897216766413268003875350993346049692830315862220 : Int) * 469025796533 * 5667088331054373208008163821426322028674567363288773560706667501326892406147919531233803029207165759419702928563753939 := rfl
  have hBridge22 : (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogH0) = N3.frac (-462104234025734434088894556222024275168545232219122959035041979172083636350283711897216766413268003875350993346049692830315862220) (2658010618495646993619083530711233861671653423805682601807115355173830545207116904357722438028719183783190013923847488912091293487) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2658010618495646993619083530711233861671653423805682601807115355173830545207116904357722438028719183783190013923847488912091293487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2658010618495646993619083530711233861671653423805682601807115355173830545207116904357722438028719183783190013923847488912091293487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-462104234025734434088894556222024275168545232219122959035041979172083636350283711897216766413268003875350993346049692830315862220 : Int) * (2658010618495646993619083530711233861671653423805682601807115355173830545207116904357722438028719183783190013923847488912091293487 : Int) = (-924208468051468868177789112444048550337090464438245918070083958344167272700567423794433532826536007750701986692099385660631724440 : Int) * 1 * 2658010618495646993619083530711233861671653423805682601807115355173830545207116904357722438028719183783190013923847488912091293487 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogH0)) = N3.frac (-924208468051468868177789112444048550337090464438245918070083958344167272700567423794433532826536007750701986692099385660631724440) (2658010618495646993619083530711233861671653423805682601807115355173830545207116904357722438028719183783190013923847488912091293487) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (113334140684826619397761583761936220907435344182506991502214740426129188558412151956984540478740613227608028423302175390091409503868586370961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53156635609083887270036755581169734657453710367397349414167730861979078509570209569331308850808297271775731557545006910489293338232650067596690845678213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80730017355 : Int) * (76633833338111765917941706041889457100075676299279061861394101110745319378862458246073585983859522628903045972778970007578369140625 : Int) * (53156635609083887270036755581169734657453710367397349414167730861979078509570209569331308850808297271775731557545006910489293338232650067596690845678213 : Int) = (6186650695365940445485131434640044228680637319454160838058464387165094410440584074363483457084064011713358125994809106290826222245252685546875 : Int) * 469025796533 * 113334140684826619397761583761936220907435344182506991502214740426129188558412151956984540478740613227608028423302175390091409503868586370961 := rfl
  have hBridge32 : ((-q11EdgeS004G010082P03LogY) * q11EdgeS004G010082P03LogP6) = N3.frac (6186650695365940445485131434640044228680637319454160838058464387165094410440584074363483457084064011713358125994809106290826222245252685546875) (53156635609083887270036755581169734657453710367397349414167730861979078509570209569331308850808297271775731557545006910489293338232650067596690845678213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (469025796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-80730017355 : Int) * (-80730017355 : Int) * (219985197813415114820089 : Int) = (6517335702138601196025 : Int) * 469025796533 * 469025796533 := rfl
  have hBridge37 : (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) = N3.frac (6517335702138601196025) (219985197813415114820089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G010082P03LogY ^ 2) = (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogY) := pow_two q11EdgeS004G010082P03LogY
  have hBridge39 : (q11EdgeS004G010082P03LogY ^ 2) = N3.frac (6517335702138601196025) (219985197813415114820089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 219985197813415114820089 - (6517335702138601196025 : Int) * 1) * (219985197813415114820089 : Int) = (213467862111276513624064 : Int) * 1 * 219985197813415114820089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G010082P03LogY ^ 2)) = N3.frac (213467862111276513624064) (219985197813415114820089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (53156635609083887270036755581169734657453710367397349414167730861979078509570209569331308850808297271775731557545006910489293338232650067596690845678213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (219985197813415114820089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (51581804018121597712411913222733703892020532813536396459475320276732822487483054699276337209075840007943164000511645067861156666254550617393482891788288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (213467862111276513624064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6186650695365940445485131434640044228680637319454160838058464387165094410440584074363483457084064011713358125994809106290826222245252685546875 : Int) * 219985197813415114820089 * (51581804018121597712411913222733703892020532813536396459475320276732822487483054699276337209075840007943164000511645067861156666254550617393482891788288 : Int) = (6186650695365940445485131434640044228680637319454160838058464387165094410440584074363483457084064011713358125994809106290826222245252685546875 : Int) * 53156635609083887270036755581169734657453710367397349414167730861979078509570209569331308850808297271775731557545006910489293338232650067596690845678213 * (213467862111276513624064 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G010082P03LogY) * q11EdgeS004G010082P03LogP6) / ((1 : Rat) - (q11EdgeS004G010082P03LogY ^ 2))) = N3.frac (6186650695365940445485131434640044228680637319454160838058464387165094410440584074363483457084064011713358125994809106290826222245252685546875) (51581804018121597712411913222733703892020532813536396459475320276732822487483054699276337209075840007943164000511645067861156666254550617393482891788288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (51581804018121597712411913222733703892020532813536396459475320276732822487483054699276337209075840007943164000511645067861156666254550617393482891788288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (25790902009060798856205956611366851946010266406768198229737660138366411243741527349638168604537920003971582000255822533930578333127275308696741445894144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6186650695365940445485131434640044228680637319454160838058464387165094410440584074363483457084064011713358125994809106290826222245252685546875 : Int) * (25790902009060798856205956611366851946010266406768198229737660138366411243741527349638168604537920003971582000255822533930578333127275308696741445894144 : Int) = (6186650695365940445485131434640044228680637319454160838058464387165094410440584074363483457084064011713358125994809106290826222245252685546875 : Int) * 1 * 51581804018121597712411913222733703892020532813536396459475320276732822487483054699276337209075840007943164000511645067861156666254550617393482891788288 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G010082P03LogY) * q11EdgeS004G010082P03LogP6) / ((1 : Rat) - (q11EdgeS004G010082P03LogY ^ 2)))) = N3.frac (6186650695365940445485131434640044228680637319454160838058464387165094410440584074363483457084064011713358125994809106290826222245252685546875) (25790902009060798856205956611366851946010266406768198229737660138366411243741527349638168604537920003971582000255822533930578333127275308696741445894144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G010082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G010082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G010082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G010082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((776591558357 : Int) * 274877906944 - (194147889589 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G010082P03LogUp - q11EdgeS004G010082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (776591558356 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (194147889589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (776591558356 : Int) = (1 : Int) * 1099511627776 * (194147889589 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G010082P03LogUp - q11EdgeS004G010082P03LogDown) / q11EdgeS004G010082P03LogDown) = N3.frac (1) (776591558356) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2658010618495646993619083530711233861671653423805682601807115355173830545207116904357722438028719183783190013923847488912091293487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (25790902009060798856205956611366851946010266406768198229737660138366411243741527349638168604537920003971582000255822533930578333127275308696741445894144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (283699922099668787418265522725035371406112930474450180527114261522030523681156800846019854649917120043687402002814047873236361664400028395664155904835584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-924208468051468868177789112444048550337090464438245918070083958344167272700567423794433532826536007750701986692099385660631724440 : Int) * 25790902009060798856205956611366851946010266406768198229737660138366411243741527349638168604537920003971582000255822533930578333127275308696741445894144 - (6186650695365940445485131434640044228680637319454160838058464387165094410440584074363483457084064011713358125994809106290826222245252685546875 : Int) * 2658010618495646993619083530711233861671653423805682601807115355173830545207116904357722438028719183783190013923847488912091293487) * (283699922099668787418265522725035371406112930474450180527114261522030523681156800846019854649917120043687402002814047873236361664400028395664155904835584 : Int) = (-98644402978095688367063880552967217229690734363846262077222030192012398753829117274436072150714397801232259698653622221288810516376867427586056641477705 : Int) * 2658010618495646993619083530711233861671653423805682601807115355173830545207116904357722438028719183783190013923847488912091293487 * 25790902009060798856205956611366851946010266406768198229737660138366411243741527349638168604537920003971582000255822533930578333127275308696741445894144 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082P03LogY) * q11EdgeS004G010082P03LogP6) / ((1 : Rat) - (q11EdgeS004G010082P03LogY ^ 2))))) = N3.frac (-98644402978095688367063880552967217229690734363846262077222030192012398753829117274436072150714397801232259698653622221288810516376867427586056641477705) (283699922099668787418265522725035371406112930474450180527114261522030523681156800846019854649917120043687402002814047873236361664400028395664155904835584) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G010082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (283699922099668787418265522725035371406112930474450180527114261522030523681156800846019854649917120043687402002814047873236361664400028395664155904835584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (135278664636454004010327111589925466254288163411355104697758799325003873673036957190523078274687347432941151620299362122171574432563795278389051392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-98644402978095688367063880552967217229690734363846262077222030192012398753829117274436072150714397801232259698653622221288810516376867427586056641477705 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 283699922099668787418265522725035371406112930474450180527114261522030523681156800846019854649917120043687402002814047873236361664400028395664155904835584) * (135278664636454004010327111589925466254288163411355104697758799325003873673036957190523078274687347432941151620299362122171574432563795278389051392000000000000000000000 : Int) = (140498733176625914965759394431818446345603581802600376953134311450937527954739891006265765286885428406010129591673062428631738513988626180581375680400879662134560288803 : Int) * 283699922099668787418265522725035371406112930474450180527114261522030523681156800846019854649917120043687402002814047873236361664400028395664155904835584 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082P03LogY) * q11EdgeS004G010082P03LogP6) / ((1 : Rat) - (q11EdgeS004G010082P03LogY ^ 2))))) + ((q11EdgeS004G010082P03LogK : Rat) * L2.lo)) = N3.frac (140498733176625914965759394431818446345603581802600376953134311450937527954739891006265765286885428406010129591673062428631738513988626180581375680400879662134560288803) (135278664636454004010327111589925466254288163411355104697758799325003873673036957190523078274687347432941151620299362122171574432563795278389051392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2658010618495646993619083530711233861671653423805682601807115355173830545207116904357722438028719183783190013923847488912091293487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (25790902009060798856205956611366851946010266406768198229737660138366411243741527349638168604537920003971582000255822533930578333127275308696741445894144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (283699922099668787418265522725035371406112930474450180527114261522030523681156800846019854649917120043687402002814047873236361664400028395664155904835584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-924208468051468868177789112444048550337090464438245918070083958344167272700567423794433532826536007750701986692099385660631724440 : Int) * 25790902009060798856205956611366851946010266406768198229737660138366411243741527349638168604537920003971582000255822533930578333127275308696741445894144 + (6186650695365940445485131434640044228680637319454160838058464387165094410440584074363483457084064011713358125994809106290826222245252685546875 : Int) * 2658010618495646993619083530711233861671653423805682601807115355173830545207116904357722438028719183783190013923847488912091293487) * (283699922099668787418265522725035371406112930474450180527114261522030523681156800846019854649917120043687402002814047873236361664400028395664155904835584 : Int) = (-98644402841989373069013190752294325667609761332872241049230491754726182236197040244743222514717761745382851440959743449403010177978690538190497559446455 : Int) * 2658010618495646993619083530711233861671653423805682601807115355173830545207116904357722438028719183783190013923847488912091293487 * 25790902009060798856205956611366851946010266406768198229737660138366411243741527349638168604537920003971582000255822533930578333127275308696741445894144 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P03LogY) * q11EdgeS004G010082P03LogP6) / ((1 : Rat) - (q11EdgeS004G010082P03LogY ^ 2))))) = N3.frac (-98644402841989373069013190752294325667609761332872241049230491754726182236197040244743222514717761745382851440959743449403010177978690538190497559446455) (283699922099668787418265522725035371406112930474450180527114261522030523681156800846019854649917120043687402002814047873236361664400028395664155904835584) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (283699922099668787418265522725035371406112930474450180527114261522030523681156800846019854649917120043687402002814047873236361664400028395664155904835584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (776591558356 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (283699922099668787418265522725035371406112930474450180527114261522030523681156800846019854649917120043687402002814047873236361664400028395664155904835584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-98644402841989373069013190752294325667609761332872241049230491754726182236197040244743222514717761745382851440959743449403010177978690538190497559446455 : Int) * 776591558356 + (1 : Int) * 283699922099668787418265522725035371406112930474450180527114261522030523681156800846019854649917120043687402002814047873236361664400028395664155904835584) * (283699922099668787418265522725035371406112930474450180527114261522030523681156800846019854649917120043687402002814047873236361664400028395664155904835584 : Int) = (-98644402841624058871289685582503775765341058579090239790174753046447214205778767393968489181896476057178731901660011780143595470798877587006721469809591 : Int) * 283699922099668787418265522725035371406112930474450180527114261522030523681156800846019854649917120043687402002814047873236361664400028395664155904835584 * 776591558356 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P03LogY) * q11EdgeS004G010082P03LogP6) / ((1 : Rat) - (q11EdgeS004G010082P03LogY ^ 2))))) + ((q11EdgeS004G010082P03LogUp - q11EdgeS004G010082P03LogDown) / q11EdgeS004G010082P03LogDown)) = N3.frac (-98644402841624058871289685582503775765341058579090239790174753046447214205778767393968489181896476057178731901660011780143595470798877587006721469809591) (283699922099668787418265522725035371406112930474450180527114261522030523681156800846019854649917120043687402002814047873236361664400028395664155904835584) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G010082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (283699922099668787418265522725035371406112930474450180527114261522030523681156800846019854649917120043687402002814047873236361664400028395664155904835584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (135278664636454004010327111589925466254288163411355104697758799325003873673036957190523078274687347432941151620299362122171574432563795278389051392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-98644402841624058871289685582503775765341058579090239790174753046447214205778767393968489181896476057178731901660011780143595470798877587006721469809591 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 283699922099668787418265522725035371406112930474450180527114261522030523681156800846019854649917120043687402002814047873236361664400028395664155904835584) * (135278664636454004010327111589925466254288163411355104697758799325003873673036957190523078274687347432941151620299362122171574432563795278389051392000000000000000000000 : Int) = (140498733241700658950144691641874169077759480292650737170161738650546371237966179994146302327681820534833203697075744104176758545719095853893471272421350308416436047837 : Int) * 283699922099668787418265522725035371406112930474450180527114261522030523681156800846019854649917120043687402002814047873236361664400028395664155904835584 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P03LogY) * q11EdgeS004G010082P03LogP6) / ((1 : Rat) - (q11EdgeS004G010082P03LogY ^ 2))))) + ((q11EdgeS004G010082P03LogUp - q11EdgeS004G010082P03LogDown) / q11EdgeS004G010082P03LogDown)) + ((q11EdgeS004G010082P03LogK : Rat) * L2.hi)) = N3.frac (140498733241700658950144691641874169077759480292650737170161738650546371237966179994146302327681820534833203697075744104176758545719095853893471272421350308416436047837) (135278664636454004010327111589925466254288163411355104697758799325003873673036957190523078274687347432941151620299362122171574432563795278389051392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (135278664636454004010327111589925466254288163411355104697758799325003873673036957190523078274687347432941151620299362122171574432563795278389051392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1141939057652 : Int) * 135278664636454004010327111589925466254288163411355104697758799325003873673036957190523078274687347432941151620299362122171574432563795278389051392000000000000000000000 ≤ (140498733176625914965759394431818446345603581802600376953134311450937527954739891006265765286885428406010129591673062428631738513988626180581375680400879662134560288803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124632573032300390426196197819361358972478878473420470991380539364086759864704775891049479406966664828848590186440038589348715584757749172271885951863293887795196592128 rfl
  have hInt115 : (140498733176625914965759394431818446345603581802600376953134311450937527954739891006265765286885428406010129591673062428631738513988626180581375680400879662134560288803 : Int) * 1099511627776 < ((1141939057652 : Int)+1) * 135278664636454004010327111589925466254288163411355104697758799325003873673036957190523078274687347432941151620299362122171574432563795278389051392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10646091604153613584130913770564107281809284937934633706378259960917113808332181299473598867720682604092561433859323532822858847806046106117165440136706112204803407871 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082P03LogY) * q11EdgeS004G010082P03LogP6) / ((1 : Rat) - (q11EdgeS004G010082P03LogY ^ 2))))) + ((q11EdgeS004G010082P03LogK : Rat) * L2.lo))) = N3.frac (1141939057652) 1099511627776 := root129_rdn_cert (1141939057652 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (135278664636454004010327111589925466254288163411355104697758799325003873673036957190523078274687347432941151620299362122171574432563795278389051392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1141939058182 : Int)-1) * 135278664636454004010327111589925466254288163411355104697758799325003873673036957190523078274687347432941151620299362122171574432563795278389051392000000000000000000000 < (140498733241700658950144691641874169077759480292650737170161738650546371237966179994146302327681820534833203697075744104176758545719095853893471272421350308416436047837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112656665726074331153073263645647717049132536305549198156232245261658788848467240059444301047611969542556908082149543019081721358895216556605776590875231829864073920511 rfl
  have hInt119 : (140498733241700658950144691641874169077759480292650737170161738650546371237966179994146302327681820534833203697075744104176758545719095853893471272421350308416436047837 : Int) * 1099511627776 ≤ (1141939058182 : Int) * 135278664636454004010327111589925466254288163411355104697758799325003873673036957190523078274687347432941151620299362122171574432563795278389051392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22621998910379672857253847944277749205155627105805906541526554063345084824569717131078777227075377890384243538149819103089853073668578721783274801124768170135926079488 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P03LogY) * q11EdgeS004G010082P03LogP6) / ((1 : Rat) - (q11EdgeS004G010082P03LogY ^ 2))))) + ((q11EdgeS004G010082P03LogUp - q11EdgeS004G010082P03LogDown) / q11EdgeS004G010082P03LogDown)) + ((q11EdgeS004G010082P03LogK : Rat) * L2.hi))) = N3.frac (1141939058182) 1099511627776 := root129_rup_cert (1141939058182 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G010082P03LogPositive.lo = N3.frac (285484764413) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G010082P03LogPositive.hi = N3.frac (570969529091) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1141939057652 : Int) * 274877906944 = (285484764413 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082P03LogY) * q11EdgeS004G010082P03LogP6) / ((1 : Rat) - (q11EdgeS004G010082P03LogY ^ 2))))) + ((q11EdgeS004G010082P03LogK : Rat) * L2.lo))) = q11EdgeS004G010082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1141939058182 : Int) * 549755813888 = (570969529091 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G010082P03LogY * q11EdgeS004G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P03LogY) * q11EdgeS004G010082P03LogP6) / ((1 : Rat) - (q11EdgeS004G010082P03LogY ^ 2))))) + ((q11EdgeS004G010082P03LogUp - q11EdgeS004G010082P03LogDown) / q11EdgeS004G010082P03LogDown)) + ((q11EdgeS004G010082P03LogK : Rat) * L2.hi))) = q11EdgeS004G010082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G010082P03LogValue : QI := ⟨((285484764413 : Rat) / 274877906944), ((570969529091 : Rat) / 549755813888)⟩
theorem q11EdgeS004G010082P03LogValue_exact : logI q11EdgeS004G010082P03LogArgument = q11EdgeS004G010082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G010082P03LogArgument q11EdgeS004G010082P03LogK q11EdgeS004G010082P03LogPositive q11EdgeS004G010082P03LogValue q11EdgeS004G010082P03LogK_exact q11EdgeS004G010082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P03LogArgument = N3.frac (1310029087366178538686587751757457248801) (463690404172224214668466550074126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (463690404172224214668466550074126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 463690404172224214668466550074126562499 rfl
  have hInt7 : (0 : Int) * 463690404172224214668466550074126562500 < (1310029087366178538686587751757457248801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1310029087366178538686587751757457248800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G010082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082P03LogPositive.lo = N3.frac (285484764413) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G010082P03LogPositive.hi = N3.frac (570969529091) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G010082P03LogValue.lo = N3.frac (285484764413) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G010082P03LogValue.hi = N3.frac (570969529091) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (285484764413 : Int) * 274877906944 = (285484764413 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G010082P03LogPositive.lo = q11EdgeS004G010082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (570969529091 : Int) * 549755813888 = (570969529091 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G010082P03LogPositive.hi = q11EdgeS004G010082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G010082P03AtanMagnitude : Rat := ((11080282158414887717 : Rat) / 4773482457812500000)
def q11EdgeS004G010082P03AtanReduced : Rat := ((4773482457812500000 : Rat) / 11080282158414887717)
def q11EdgeS004G010082P03AtanRatio : Rat := ((-1533317242789887717 : Rat) / 26934046774642275434)
def q11EdgeS004G010082P03AtanDown : Rat := ((-62593644083 : Rat) / 1099511627776)
def q11EdgeS004G010082P03AtanUp : Rat := ((-31296822041 : Rat) / 549755813888)
def q11EdgeS004G010082P03AtanIndex : Nat := 2
theorem q11EdgeS004G010082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G010082P03AtanArgument = q11EdgeS004G010082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G010082P03AtanArgument = N3.frac (11080282158414887717) (4773482457812500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4773482457812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4773482457812499999 rfl
  have hInt5 : (0 : Int) * 4773482457812500000 ≤ (11080282158414887717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11080282158414887717 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G010082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G010082P03AtanMagnitude = N3.frac (11080282158414887717) (4773482457812500000) := rfl
  have hInt8 : (4773482457812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4773482457812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11080282158414887717 : Int) * 4773482457812500000 = (11080282158414887717 : Int) * 4773482457812500000 := rfl
  have hBridge11 : q11EdgeS004G010082P03AtanArgument = q11EdgeS004G010082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G010082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G010082P03AtanMagnitude = q11EdgeS004G010082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G010082P03AtanMagnitude = N3.frac (11080282158414887717) (4773482457812500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4773482457812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4773482457812499999 rfl
  have hInt5 : (1 : Int) * 4773482457812500000 < (11080282158414887717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6306799700602387716 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G010082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4773482457812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11080282158414887717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11080282158414887717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4773482457812500000 * (11080282158414887717 : Int) = (4773482457812500000 : Int) * 1 * (11080282158414887717 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G010082P03AtanMagnitude) = N3.frac (4773482457812500000) (11080282158414887717) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G010082P03AtanReduced = N3.frac (4773482457812500000) (11080282158414887717) := rfl
  have hInt14 : (11080282158414887717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11080282158414887717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4773482457812500000 : Int) * 11080282158414887717 = (4773482457812500000 : Int) * 11080282158414887717 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G010082P03AtanMagnitude) = q11EdgeS004G010082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G010082P03AtanIndex_exact : atIdx q11EdgeS004G010082P03AtanReduced = q11EdgeS004G010082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G010082P03AtanReduced = N3.frac (4773482457812500000) (11080282158414887717) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11080282158414887717 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11080282158414887716 rfl
  have hInt12 : (1 : Int) * 11080282158414887717 ≤ (4773482457812500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27107577504085112283 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (11080282158414887717 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11080282158414887716 rfl
  have hInt24 : (3 : Int) * 11080282158414887717 ≤ (4773482457812500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4947013187255336849 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (11080282158414887717 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11080282158414887716 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (4773482457812500000 : Int) * 8 < (5 : Int) * 11080282158414887717 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17213551129574438584 rfl
  have hBridge37 : q11EdgeS004G010082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G010082P03AtanIndex]
theorem q11EdgeS004G010082P03AtanRatio_exact : (q11EdgeS004G010082P03AtanReduced - (q11EdgeS004G010082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G010082P03AtanReduced * ((q11EdgeS004G010082P03AtanIndex : Rat) / 4)) = q11EdgeS004G010082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G010082P03AtanReduced = N3.frac (4773482457812500000) (11080282158414887717) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G010082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G010082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G010082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G010082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11080282158414887717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22160564316829775434 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4773482457812500000 : Int) * 2 - (1 : Int) * 11080282158414887717) * (22160564316829775434 : Int) = (-1533317242789887717 : Int) * 11080282158414887717 * 2 := rfl
  have hBridge16 : (q11EdgeS004G010082P03AtanReduced - ((q11EdgeS004G010082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1533317242789887717) (22160564316829775434) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11080282158414887717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11080282158414887717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4773482457812500000 : Int) * (1 : Int) * (11080282158414887717 : Int) = (2386741228906250000 : Int) * 11080282158414887717 * 2 := rfl
  have hBridge22 : (q11EdgeS004G010082P03AtanReduced * ((q11EdgeS004G010082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2386741228906250000) (11080282158414887717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11080282158414887717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11080282158414887717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11080282158414887717 + (2386741228906250000 : Int) * 1) * (11080282158414887717 : Int) = (13467023387321137717 : Int) * 1 * 11080282158414887717 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G010082P03AtanReduced * ((q11EdgeS004G010082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (13467023387321137717) (11080282158414887717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22160564316829775434 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11080282158414887717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26934046774642275434 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13467023387321137717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1533317242789887717 : Int) * 11080282158414887717 * (26934046774642275434 : Int) = (-1533317242789887717 : Int) * 22160564316829775434 * (13467023387321137717 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082P03AtanReduced - ((q11EdgeS004G010082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082P03AtanReduced * ((q11EdgeS004G010082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1533317242789887717) (26934046774642275434) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G010082P03AtanRatio = N3.frac (-1533317242789887717) (26934046774642275434) := rfl
  have hInt35 : (26934046774642275434 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (26934046774642275434 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1533317242789887717 : Int) * 26934046774642275434 = (-1533317242789887717 : Int) * 26934046774642275434 := rfl
  have hBridge38 : ((q11EdgeS004G010082P03AtanReduced - ((q11EdgeS004G010082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082P03AtanReduced * ((q11EdgeS004G010082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G010082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G010082P03AtanDown_exact : rdn q11EdgeS004G010082P03AtanRatio = q11EdgeS004G010082P03AtanDown := by
  have hBridge1 : q11EdgeS004G010082P03AtanRatio = N3.frac (-1533317242789887717) (26934046774642275434) := rfl
  have hInt2 : 0 < (26934046774642275434 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-62593644083 : Int) * 26934046774642275434 ≤ (-1533317242789887717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9915054890111929630 rfl
  have hInt4 : (-1533317242789887717 : Int) * 1099511627776 < ((-62593644083 : Int)+1) * 26934046774642275434 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17018991884530345803 rfl
  have hBridge5 : (rdn q11EdgeS004G010082P03AtanRatio) = N3.frac (-62593644083) 1099511627776 := root129_rdn_cert (-62593644083 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082P03AtanDown = N3.frac (-62593644083) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-62593644083 : Int) * 1099511627776 = (-62593644083 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G010082P03AtanRatio) = q11EdgeS004G010082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G010082P03AtanUp_exact : rup q11EdgeS004G010082P03AtanRatio = q11EdgeS004G010082P03AtanUp := by
  have hBridge1 : q11EdgeS004G010082P03AtanRatio = N3.frac (-1533317242789887717) (26934046774642275434) := rfl
  have hInt2 : 0 < (26934046774642275434 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-62593644082 : Int)-1) * 26934046774642275434 < (-1533317242789887717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9915054890111929629 rfl
  have hInt4 : (-1533317242789887717 : Int) * 1099511627776 ≤ (-62593644082 : Int) * 26934046774642275434 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17018991884530345804 rfl
  have hBridge5 : (rup q11EdgeS004G010082P03AtanRatio) = N3.frac (-62593644082) 1099511627776 := root129_rup_cert (-62593644082 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082P03AtanUp = N3.frac (-31296822041) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-62593644082 : Int) * 549755813888 = (-31296822041 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G010082P03AtanRatio) = q11EdgeS004G010082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G010082P03AtanH0 : Rat := ((8937848706989387673743419018431366948611745914979919210528639183586703410650070290163318434476544665528441026508017212334893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G010082P03AtanH1 : Rat := ((2462278850271165397368443074837013377987706236243453774698949612532349795029836853499286314746362523 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G010082P03AtanH2 : Rat := ((1221597716553832721315688853118885611086778986167056392320389907445503470813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G010082P03AtanH3 : Rat := ((144324916504037350577842003800666889600779050099119 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G010082P03AtanH4 : Rat := ((13262922337244617393569935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G010082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082P03AtanP1 : Rat := ((3917964279589280910889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G010082P03AtanP2 : Rat := ((15350444096137552959666620260000169558770321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G010082P03AtanP3 : Rat := ((60142491644499098045967155422050180729786270772250182977618925369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G010082P03AtanP4 : Rat := ((235636133948644255251222515013500222384878725926613489772482791359357096592769630443041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G010082P03AtanP5 : Rat := ((923213955791303288204467487984492499240491927106668231921951991508334701514943310165479228251250105111173449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G010082P03AtanP6 : Rat := ((3617119301208643822854481844597692808566369403450623178852163864655453668022634139882578917264396001867678301448097555638391786161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G010082P03AtanH6_exact : hsum (-q11EdgeS004G010082P03AtanDown ^ 2) 6 0 = q11EdgeS004G010082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G010082P03AtanDown = N3.frac (-62593644083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62593644083 : Int) * (-62593644083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3917964279589280910889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P03AtanDown ^ 2) = (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) := pow_two q11EdgeS004G010082P03AtanDown
  have hBridge8 : (q11EdgeS004G010082P03AtanDown ^ 2) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P03AtanDown ^ 2)) = N3.frac (-3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G010082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G010082P03AtanH5_exact : hsum (-q11EdgeS004G010082P03AtanDown ^ 2) 5 1 = q11EdgeS004G010082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G010082P03AtanDown = N3.frac (-62593644083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62593644083 : Int) * (-62593644083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3917964279589280910889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P03AtanDown ^ 2) = (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) := pow_two q11EdgeS004G010082P03AtanDown
  have hBridge8 : (q11EdgeS004G010082P03AtanDown ^ 2) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P03AtanDown ^ 2)) = N3.frac (-3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3917964279589280910889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P03AtanDown ^ 2)) * q11EdgeS004G010082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082P03AtanDown ^ 2)) * q11EdgeS004G010082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082P03AtanDown ^ 2)) * q11EdgeS004G010082P03AtanH6)) = q11EdgeS004G010082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P03AtanDown ^ 2) 5 0 q11EdgeS004G010082P03AtanH6 q11EdgeS004G010082P03AtanH5 q11EdgeS004G010082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b6f3b8b30cf6167b : q11EdgeS004G010082P03AtanH4 = N3.frac (13262922337244617393569935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P03AtanH4_exact : hsum (-q11EdgeS004G010082P03AtanDown ^ 2) 4 2 = q11EdgeS004G010082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G010082P03AtanDown = N3.frac (-62593644083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62593644083 : Int) * (-62593644083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3917964279589280910889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P03AtanDown ^ 2) = (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) := pow_two q11EdgeS004G010082P03AtanDown
  have hBridge8 : (q11EdgeS004G010082P03AtanDown ^ 2) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P03AtanDown ^ 2)) = N3.frac (-3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P03AtanH4 = N3.frac (13262922337244617393569935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6f3b8b30cf6167b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3917964279589280910889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3917964279589280910889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P03AtanDown ^ 2)) * q11EdgeS004G010082P03AtanH5) = N3.frac (-3917964279589280910889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3917964279589280910889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13262922337244617393569935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082P03AtanDown ^ 2)) * q11EdgeS004G010082P03AtanH5)) = N3.frac (13262922337244617393569935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13262922337244617393569935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13262922337244617393569935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082P03AtanDown ^ 2)) * q11EdgeS004G010082P03AtanH5)) = q11EdgeS004G010082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P03AtanDown ^ 2) 4 1 q11EdgeS004G010082P03AtanH5 q11EdgeS004G010082P03AtanH4 q11EdgeS004G010082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6f6135025dd76c8b : q11EdgeS004G010082P03AtanH3 = N3.frac (144324916504037350577842003800666889600779050099119) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P03AtanH3_exact : hsum (-q11EdgeS004G010082P03AtanDown ^ 2) 3 3 = q11EdgeS004G010082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G010082P03AtanDown = N3.frac (-62593644083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62593644083 : Int) * (-62593644083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3917964279589280910889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P03AtanDown ^ 2) = (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) := pow_two q11EdgeS004G010082P03AtanDown
  have hBridge8 : (q11EdgeS004G010082P03AtanDown ^ 2) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P03AtanDown ^ 2)) = N3.frac (-3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P03AtanH3 = N3.frac (144324916504037350577842003800666889600779050099119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6f6135025dd76c8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P03AtanH4 = N3.frac (13262922337244617393569935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6f3b8b30cf6167b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3917964279589280910889 : Int) * (13262922337244617393569935 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-51963655960291189188970662606447049308324522215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P03AtanDown ^ 2)) * q11EdgeS004G010082P03AtanH4) = N3.frac (-51963655960291189188970662606447049308324522215) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-51963655960291189188970662606447049308324522215 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144324916504037350577842003800666889600779050099119 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082P03AtanDown ^ 2)) * q11EdgeS004G010082P03AtanH4)) = N3.frac (144324916504037350577842003800666889600779050099119) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144324916504037350577842003800666889600779050099119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144324916504037350577842003800666889600779050099119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082P03AtanDown ^ 2)) * q11EdgeS004G010082P03AtanH4)) = q11EdgeS004G010082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P03AtanDown ^ 2) 3 2 q11EdgeS004G010082P03AtanH4 q11EdgeS004G010082P03AtanH3 q11EdgeS004G010082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4f7b4b57fc673b38 : q11EdgeS004G010082P03AtanH2 = N3.frac (1221597716553832721315688853118885611086778986167056392320389907445503470813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P03AtanH2_exact : hsum (-q11EdgeS004G010082P03AtanDown ^ 2) 2 4 = q11EdgeS004G010082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G010082P03AtanDown = N3.frac (-62593644083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62593644083 : Int) * (-62593644083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3917964279589280910889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P03AtanDown ^ 2) = (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) := pow_two q11EdgeS004G010082P03AtanDown
  have hBridge8 : (q11EdgeS004G010082P03AtanDown ^ 2) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P03AtanDown ^ 2)) = N3.frac (-3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P03AtanH2 = N3.frac (1221597716553832721315688853118885611086778986167056392320389907445503470813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4f7b4b57fc673b38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P03AtanH3 = N3.frac (144324916504037350577842003800666889600779050099119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6f6135025dd76c8b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3917964279589280910889 : Int) * (144324916504037350577842003800666889600779050099119 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-565459867517523817107262979191384076333470873549509131576638010056406791 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P03AtanDown ^ 2)) * q11EdgeS004G010082P03AtanH3) = N3.frac (-565459867517523817107262979191384076333470873549509131576638010056406791) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-565459867517523817107262979191384076333470873549509131576638010056406791 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221597716553832721315688853118885611086778986167056392320389907445503470813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082P03AtanDown ^ 2)) * q11EdgeS004G010082P03AtanH3)) = N3.frac (1221597716553832721315688853118885611086778986167056392320389907445503470813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221597716553832721315688853118885611086778986167056392320389907445503470813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221597716553832721315688853118885611086778986167056392320389907445503470813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082P03AtanDown ^ 2)) * q11EdgeS004G010082P03AtanH3)) = q11EdgeS004G010082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P03AtanDown ^ 2) 2 3 q11EdgeS004G010082P03AtanH3 q11EdgeS004G010082P03AtanH2 q11EdgeS004G010082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c22fe68b4e61e0b3 : q11EdgeS004G010082P03AtanH1 = N3.frac (2462278850271165397368443074837013377987706236243453774698949612532349795029836853499286314746362523) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P03AtanH1_exact : hsum (-q11EdgeS004G010082P03AtanDown ^ 2) 1 5 = q11EdgeS004G010082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G010082P03AtanDown = N3.frac (-62593644083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62593644083 : Int) * (-62593644083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3917964279589280910889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P03AtanDown ^ 2) = (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) := pow_two q11EdgeS004G010082P03AtanDown
  have hBridge8 : (q11EdgeS004G010082P03AtanDown ^ 2) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P03AtanDown ^ 2)) = N3.frac (-3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P03AtanH1 = N3.frac (2462278850271165397368443074837013377987706236243453774698949612532349795029836853499286314746362523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c22fe68b4e61e0b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P03AtanH2 = N3.frac (1221597716553832721315688853118885611086778986167056392320389907445503470813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4f7b4b57fc673b38
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3917964279589280910889 : Int) * (1221597716553832721315688853118885611086778986167056392320389907445503470813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4786176217485747797806995788819314378417487078480174589883444502313988246802981777234895665382757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P03AtanDown ^ 2)) * q11EdgeS004G010082P03AtanH2) = N3.frac (-4786176217485747797806995788819314378417487078480174589883444502313988246802981777234895665382757) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4786176217485747797806995788819314378417487078480174589883444502313988246802981777234895665382757 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462278850271165397368443074837013377987706236243453774698949612532349795029836853499286314746362523 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082P03AtanDown ^ 2)) * q11EdgeS004G010082P03AtanH2)) = N3.frac (2462278850271165397368443074837013377987706236243453774698949612532349795029836853499286314746362523) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462278850271165397368443074837013377987706236243453774698949612532349795029836853499286314746362523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462278850271165397368443074837013377987706236243453774698949612532349795029836853499286314746362523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082P03AtanDown ^ 2)) * q11EdgeS004G010082P03AtanH2)) = q11EdgeS004G010082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P03AtanDown ^ 2) 1 4 q11EdgeS004G010082P03AtanH2 q11EdgeS004G010082P03AtanH1 q11EdgeS004G010082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_de9e37f87dc510ef : q11EdgeS004G010082P03AtanH0 = N3.frac (8937848706989387673743419018431366948611745914979919210528639183586703410650070290163318434476544665528441026508017212334893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P03AtanH0_exact : hsum (-q11EdgeS004G010082P03AtanDown ^ 2) 0 6 = q11EdgeS004G010082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G010082P03AtanDown = N3.frac (-62593644083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62593644083 : Int) * (-62593644083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3917964279589280910889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P03AtanDown ^ 2) = (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) := pow_two q11EdgeS004G010082P03AtanDown
  have hBridge8 : (q11EdgeS004G010082P03AtanDown ^ 2) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P03AtanDown ^ 2)) = N3.frac (-3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P03AtanH0 = N3.frac (8937848706989387673743419018431366948611745914979919210528639183586703410650070290163318434476544665528441026508017212334893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_de9e37f87dc510ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P03AtanH1 = N3.frac (2462278850271165397368443074837013377987706236243453774698949612532349795029836853499286314746362523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c22fe68b4e61e0b3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3917964279589280910889 : Int) * (2462278850271165397368443074837013377987706236243453774698949612532349795029836853499286314746362523 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-9647120581750589414340912559069195940684657173340261429595486826640599638284449228402714639132920396963464377552852212947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P03AtanDown ^ 2)) * q11EdgeS004G010082P03AtanH1) = N3.frac (-9647120581750589414340912559069195940684657173340261429595486826640599638284449228402714639132920396963464377552852212947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-9647120581750589414340912559069195940684657173340261429595486826640599638284449228402714639132920396963464377552852212947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8937848706989387673743419018431366948611745914979919210528639183586703410650070290163318434476544665528441026508017212334893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082P03AtanDown ^ 2)) * q11EdgeS004G010082P03AtanH1)) = N3.frac (8937848706989387673743419018431366948611745914979919210528639183586703410650070290163318434476544665528441026508017212334893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8937848706989387673743419018431366948611745914979919210528639183586703410650070290163318434476544665528441026508017212334893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8937848706989387673743419018431366948611745914979919210528639183586703410650070290163318434476544665528441026508017212334893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082P03AtanDown ^ 2)) * q11EdgeS004G010082P03AtanH1)) = q11EdgeS004G010082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P03AtanDown ^ 2) 0 5 q11EdgeS004G010082P03AtanH1 q11EdgeS004G010082P03AtanH0 q11EdgeS004G010082P03AtanH1_exact hBridge33
theorem q11EdgeS004G010082P03AtanP0_exact : (q11EdgeS004G010082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G010082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G010082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6d5b67155eed39ec : q11EdgeS004G010082P03AtanP1 = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P03AtanP1_exact : (q11EdgeS004G010082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G010082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G010082P03AtanP1 = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6d5b67155eed39ec
  have hBridge2 : q11EdgeS004G010082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082P03AtanDown = N3.frac (-62593644083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62593644083 : Int) * (-62593644083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3917964279589280910889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P03AtanDown ^ 2) = (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) := pow_two q11EdgeS004G010082P03AtanDown
  have hBridge10 : (q11EdgeS004G010082P03AtanDown ^ 2) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3917964279589280910889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3917964279589280910889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P03AtanP0 * (q11EdgeS004G010082P03AtanDown ^ 2)) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3917964279589280910889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3917964279589280910889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P03AtanP0 * (q11EdgeS004G010082P03AtanDown ^ 2)) = q11EdgeS004G010082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P03AtanDown ^ 2) 0 q11EdgeS004G010082P03AtanP0 q11EdgeS004G010082P03AtanP1 q11EdgeS004G010082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ccc728ea642eccf8 : q11EdgeS004G010082P03AtanP2 = N3.frac (15350444096137552959666620260000169558770321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P03AtanP2_exact : (q11EdgeS004G010082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G010082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G010082P03AtanP2 = N3.frac (15350444096137552959666620260000169558770321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ccc728ea642eccf8
  have hBridge2 : q11EdgeS004G010082P03AtanP1 = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6d5b67155eed39ec
  have hBridge3 : q11EdgeS004G010082P03AtanDown = N3.frac (-62593644083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62593644083 : Int) * (-62593644083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3917964279589280910889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P03AtanDown ^ 2) = (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) := pow_two q11EdgeS004G010082P03AtanDown
  have hBridge10 : (q11EdgeS004G010082P03AtanDown ^ 2) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3917964279589280910889 : Int) * (3917964279589280910889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (15350444096137552959666620260000169558770321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P03AtanP1 * (q11EdgeS004G010082P03AtanDown ^ 2)) = N3.frac (15350444096137552959666620260000169558770321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15350444096137552959666620260000169558770321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (15350444096137552959666620260000169558770321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P03AtanP1 * (q11EdgeS004G010082P03AtanDown ^ 2)) = q11EdgeS004G010082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P03AtanDown ^ 2) 1 q11EdgeS004G010082P03AtanP1 q11EdgeS004G010082P03AtanP2 q11EdgeS004G010082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_32d563adf644d3ce : q11EdgeS004G010082P03AtanP3 = N3.frac (60142491644499098045967155422050180729786270772250182977618925369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P03AtanP3_exact : (q11EdgeS004G010082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G010082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G010082P03AtanP3 = N3.frac (60142491644499098045967155422050180729786270772250182977618925369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_32d563adf644d3ce
  have hBridge2 : q11EdgeS004G010082P03AtanP2 = N3.frac (15350444096137552959666620260000169558770321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ccc728ea642eccf8
  have hBridge3 : q11EdgeS004G010082P03AtanDown = N3.frac (-62593644083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62593644083 : Int) * (-62593644083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3917964279589280910889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P03AtanDown ^ 2) = (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) := pow_two q11EdgeS004G010082P03AtanDown
  have hBridge10 : (q11EdgeS004G010082P03AtanDown ^ 2) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15350444096137552959666620260000169558770321 : Int) * (3917964279589280910889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (60142491644499098045967155422050180729786270772250182977618925369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P03AtanP2 * (q11EdgeS004G010082P03AtanDown ^ 2)) = N3.frac (60142491644499098045967155422050180729786270772250182977618925369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60142491644499098045967155422050180729786270772250182977618925369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (60142491644499098045967155422050180729786270772250182977618925369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P03AtanP2 * (q11EdgeS004G010082P03AtanDown ^ 2)) = q11EdgeS004G010082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P03AtanDown ^ 2) 2 q11EdgeS004G010082P03AtanP2 q11EdgeS004G010082P03AtanP3 q11EdgeS004G010082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0c7a8c70939a7013 : q11EdgeS004G010082P03AtanP4 = N3.frac (235636133948644255251222515013500222384878725926613489772482791359357096592769630443041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P03AtanP4_exact : (q11EdgeS004G010082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G010082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G010082P03AtanP4 = N3.frac (235636133948644255251222515013500222384878725926613489772482791359357096592769630443041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c7a8c70939a7013
  have hBridge2 : q11EdgeS004G010082P03AtanP3 = N3.frac (60142491644499098045967155422050180729786270772250182977618925369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_32d563adf644d3ce
  have hBridge3 : q11EdgeS004G010082P03AtanDown = N3.frac (-62593644083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62593644083 : Int) * (-62593644083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3917964279589280910889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P03AtanDown ^ 2) = (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) := pow_two q11EdgeS004G010082P03AtanDown
  have hBridge10 : (q11EdgeS004G010082P03AtanDown ^ 2) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60142491644499098045967155422050180729786270772250182977618925369 : Int) * (3917964279589280910889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (235636133948644255251222515013500222384878725926613489772482791359357096592769630443041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P03AtanP3 * (q11EdgeS004G010082P03AtanDown ^ 2)) = N3.frac (235636133948644255251222515013500222384878725926613489772482791359357096592769630443041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (235636133948644255251222515013500222384878725926613489772482791359357096592769630443041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (235636133948644255251222515013500222384878725926613489772482791359357096592769630443041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P03AtanP3 * (q11EdgeS004G010082P03AtanDown ^ 2)) = q11EdgeS004G010082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P03AtanDown ^ 2) 3 q11EdgeS004G010082P03AtanP3 q11EdgeS004G010082P03AtanP4 q11EdgeS004G010082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bf95fcaede0f3f1a : q11EdgeS004G010082P03AtanP5 = N3.frac (923213955791303288204467487984492499240491927106668231921951991508334701514943310165479228251250105111173449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P03AtanP5_exact : (q11EdgeS004G010082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G010082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G010082P03AtanP5 = N3.frac (923213955791303288204467487984492499240491927106668231921951991508334701514943310165479228251250105111173449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bf95fcaede0f3f1a
  have hBridge2 : q11EdgeS004G010082P03AtanP4 = N3.frac (235636133948644255251222515013500222384878725926613489772482791359357096592769630443041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c7a8c70939a7013
  have hBridge3 : q11EdgeS004G010082P03AtanDown = N3.frac (-62593644083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62593644083 : Int) * (-62593644083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3917964279589280910889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P03AtanDown ^ 2) = (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) := pow_two q11EdgeS004G010082P03AtanDown
  have hBridge10 : (q11EdgeS004G010082P03AtanDown ^ 2) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (235636133948644255251222515013500222384878725926613489772482791359357096592769630443041 : Int) * (3917964279589280910889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (923213955791303288204467487984492499240491927106668231921951991508334701514943310165479228251250105111173449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P03AtanP4 * (q11EdgeS004G010082P03AtanDown ^ 2)) = N3.frac (923213955791303288204467487984492499240491927106668231921951991508334701514943310165479228251250105111173449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (923213955791303288204467487984492499240491927106668231921951991508334701514943310165479228251250105111173449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (923213955791303288204467487984492499240491927106668231921951991508334701514943310165479228251250105111173449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P03AtanP4 * (q11EdgeS004G010082P03AtanDown ^ 2)) = q11EdgeS004G010082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P03AtanDown ^ 2) 4 q11EdgeS004G010082P03AtanP4 q11EdgeS004G010082P03AtanP5 q11EdgeS004G010082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aeceb95277423f8f : q11EdgeS004G010082P03AtanP6 = N3.frac (3617119301208643822854481844597692808566369403450623178852163864655453668022634139882578917264396001867678301448097555638391786161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G010082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P03AtanP6_exact : (q11EdgeS004G010082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G010082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G010082P03AtanP6 = N3.frac (3617119301208643822854481844597692808566369403450623178852163864655453668022634139882578917264396001867678301448097555638391786161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aeceb95277423f8f
  have hBridge2 : q11EdgeS004G010082P03AtanP5 = N3.frac (923213955791303288204467487984492499240491927106668231921951991508334701514943310165479228251250105111173449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bf95fcaede0f3f1a
  have hBridge3 : q11EdgeS004G010082P03AtanDown = N3.frac (-62593644083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62593644083 : Int) * (-62593644083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3917964279589280910889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P03AtanDown ^ 2) = (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanDown) := pow_two q11EdgeS004G010082P03AtanDown
  have hBridge10 : (q11EdgeS004G010082P03AtanDown ^ 2) = N3.frac (3917964279589280910889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (923213955791303288204467487984492499240491927106668231921951991508334701514943310165479228251250105111173449 : Int) * (3917964279589280910889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3617119301208643822854481844597692808566369403450623178852163864655453668022634139882578917264396001867678301448097555638391786161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P03AtanP5 * (q11EdgeS004G010082P03AtanDown ^ 2)) = N3.frac (3617119301208643822854481844597692808566369403450623178852163864655453668022634139882578917264396001867678301448097555638391786161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3617119301208643822854481844597692808566369403450623178852163864655453668022634139882578917264396001867678301448097555638391786161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3617119301208643822854481844597692808566369403450623178852163864655453668022634139882578917264396001867678301448097555638391786161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P03AtanP5 * (q11EdgeS004G010082P03AtanDown ^ 2)) = q11EdgeS004G010082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P03AtanDown ^ 2) 5 q11EdgeS004G010082P03AtanP5 q11EdgeS004G010082P03AtanP6 q11EdgeS004G010082P03AtanP5_exact hBridge19
def q11EdgeS004G010082P03AtanSeries : QI := ⟨((-8792375764685493919431595991635624033004060431687468968410180845176247468654419550920972074900614125169933367177757946133976255249772529345880141331722661231067 : Rat) / (45045 * 2 ^ 520)), ((-8792375764544873186970472572540624411659359118261254487236016352676675244564880569789691007280488739008025866645609614327156577598927942295334378157207798187557 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G010082P03AtanShifted : QI := ⟨((5997972133127049976329074688643547576248966774280253262209977204947626007233925178143201975869763078705790528001832962417196166816769788924636431566124516732442794885286632213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1199594426628092122886812096244549879298758449883469268925876730453465818439213353354599933900152702231709822405613821907368368377395080501367236171875844835780297459574314031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G010082P03AtanPositive : QI := ⟨((3432680169064007263107781629328529812087128112902916042651679734881057612397726977167121255639824768065625542793956796974677474714551338580053518223847143992916686486854888401 : Rat) / (859165191650390625 * 2 ^ 520)), ((17163400845333446953717618879188191735947838104598472897583604442206996073671913904303349145259648555443244748650430308372463893986225278181772436073045131176085716609491100907 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G010082P03AtanValue : QI := ⟨((1249852583 : Rat) / 1073741824), ((639924522497 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9394515ab38fb374 : q11EdgeS004G010082P03AtanSeries.lo = N3.frac (-8792375764685493919431595991635624033004060431687468968410180845176247468654419550920972074900614125169933367177757946133976255249772529345880141331722661231067) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63b73f9153f859c7 : q11EdgeS004G010082P03AtanSeries.hi = N3.frac (-8792375764544873186970472572540624411659359118261254487236016352676675244564880569789691007280488739008025866645609614327156577598927942295334378157207798187557) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P03AtanSeries_exact : atser q11EdgeS004G010082P03AtanRatio = q11EdgeS004G010082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G010082P03AtanRatio q11EdgeS004G010082P03AtanDown q11EdgeS004G010082P03AtanUp q11EdgeS004G010082P03AtanH0 q11EdgeS004G010082P03AtanP6 q11EdgeS004G010082P03AtanSeries
    q11EdgeS004G010082P03AtanDown_exact q11EdgeS004G010082P03AtanUp_exact q11EdgeS004G010082P03AtanH0_exact q11EdgeS004G010082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P03AtanDown = N3.frac (-62593644083) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G010082P03AtanUp = N3.frac (-31296822041) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G010082P03AtanH0 = N3.frac (8937848706989387673743419018431366948611745914979919210528639183586703410650070290163318434476544665528441026508017212334893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_de9e37f87dc510ef
  have hBridge7 : q11EdgeS004G010082P03AtanP6 = N3.frac (3617119301208643822854481844597692808566369403450623178852163864655453668022634139882578917264396001867678301448097555638391786161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aeceb95277423f8f
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-62593644083 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62593644082 rfl
  have hBridge11 : q11EdgeS004G010082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-62593644083 : Int) * (8937848706989387673743419018431366948611745914979919210528639183586703410650070290163318434476544665528441026508017212334893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-559452520832995486508402894303226199744573374755482241155923987335753808657512691401415290029817593205739516727097997734928129843888119 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanH0) = N3.frac (-559452520832995486508402894303226199744573374755482241155923987335753808657512691401415290029817593205739516727097997734928129843888119) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G010082P03AtanDown) = N3.frac (62593644083) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-62593644083) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (62593644083 : Int) * (3617119301208643822854481844597692808566369403450623178852163864655453668022634139882578917264396001867678301448097555638391786161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (226408678145603523170869937682133299982371979923089339321622397418637250321105599739934980159407107348873658862384201895091785313472278935363 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G010082P03AtanDown) * q11EdgeS004G010082P03AtanP6) = N3.frac (226408678145603523170869937682133299982371979923089339321622397418637250321105599739934980159407107348873658862384201895091785313472278935363) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (226408678145603523170869937682133299982371979923089339321622397418637250321105599739934980159407107348873658862384201895091785313472278935363 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (226408678145603523170869937682133299982371979923089339321622397418637250321105599739934980159407107348873658862384201895091785313472278935363 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G010082P03AtanDown) * q11EdgeS004G010082P03AtanP6) / (13 : Rat)) = N3.frac (226408678145603523170869937682133299982371979923089339321622397418637250321105599739934980159407107348873658862384201895091785313472278935363) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-559452520832995486508402894303226199744573374755482241155923987335753808657512691401415290029817593205739516727097997734928129843888119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (226408678145603523170869937682133299982371979923089339321622397418637250321105599739934980159407107348873658862384201895091785313472278935363 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8792375764685493919431595991635624033004060431687468968410180845176247468654419550920972074900614125169933367177757946133976255249772529345880141331722661231067 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanH0) - (((-q11EdgeS004G010082P03AtanDown) * q11EdgeS004G010082P03AtanP6) / (13 : Rat))) = N3.frac (-8792375764685493919431595991635624033004060431687468968410180845176247468654419550920972074900614125169933367177757946133976255249772529345880141331722661231067) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-559452520832995486508402894303226199744573374755482241155923987335753808657512691401415290029817593205739516727097997734928129843888119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (226408678145603523170869937682133299982371979923089339321622397418637250321105599739934980159407107348873658862384201895091785313472278935363 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8792375764685492350419456442603208458875392294503700090572359978167125969811205439764827349638807927420520862486504018439520338927253396359807918968829639165477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanH0) + (((-q11EdgeS004G010082P03AtanDown) * q11EdgeS004G010082P03AtanP6) / (13 : Rat))) = N3.frac (-8792375764685492350419456442603208458875392294503700090572359978167125969811205439764827349638807927420520862486504018439520338927253396359807918968829639165477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-31296822041 : Int) * 1099511627776 - (-62593644083 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G010082P03AtanUp - q11EdgeS004G010082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-8792375764685492350419456442603208458875392294503700090572359978167125969811205439764827349638807927420520862486504018439520338927253396359807918968829639165477 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8792375764544873186970472572540624411659359118261254487236016352676675244564880569789691007280488739008025866645609614327156577598927942295334378157207798187557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanH0) + (((-q11EdgeS004G010082P03AtanDown) * q11EdgeS004G010082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G010082P03AtanUp - q11EdgeS004G010082P03AtanDown)) = N3.frac (-8792375764544873186970472572540624411659359118261254487236016352676675244564880569789691007280488739008025866645609614327156577598927942295334378157207798187557) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G010082P03AtanSeries.lo = N3.frac (-8792375764685493919431595991635624033004060431687468968410180845176247468654419550920972074900614125169933367177757946133976255249772529345880141331722661231067) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9394515ab38fb374
  have hBridge53 : q11EdgeS004G010082P03AtanSeries.hi = N3.frac (-8792375764544873186970472572540624411659359118261254487236016352676675244564880569789691007280488739008025866645609614327156577598927942295334378157207798187557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63b73f9153f859c7
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-8792375764685493919431595991635624033004060431687468968410180845176247468654419550920972074900614125169933367177757946133976255249772529345880141331722661231067 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8792375764685493919431595991635624033004060431687468968410180845176247468654419550920972074900614125169933367177757946133976255249772529345880141331722661231067 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanH0) - (((-q11EdgeS004G010082P03AtanDown) * q11EdgeS004G010082P03AtanP6) / (13 : Rat))) = q11EdgeS004G010082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-8792375764544873186970472572540624411659359118261254487236016352676675244564880569789691007280488739008025866645609614327156577598927942295334378157207798187557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8792375764544873186970472572540624411659359118261254487236016352676675244564880569789691007280488739008025866645609614327156577598927942295334378157207798187557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G010082P03AtanDown * q11EdgeS004G010082P03AtanH0) + (((-q11EdgeS004G010082P03AtanDown) * q11EdgeS004G010082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G010082P03AtanUp - q11EdgeS004G010082P03AtanDown)) = q11EdgeS004G010082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0f2ed20c1975998d : q11EdgeS004G010082P03AtanShifted.lo = N3.frac (5997972133127049976329074688643547576248966774280253262209977204947626007233925178143201975869763078705790528001832962417196166816769788924636431566124516732442794885286632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f3f656e78c4bfd7 : q11EdgeS004G010082P03AtanShifted.hi = N3.frac (1199594426628092122886812096244549879298758449883469268925876730453465818439213353354599933900152702231709822405613821907368368377395080501367236171875844835780297459574314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P03AtanShifted_exact : atanS q11EdgeS004G010082P03AtanReduced = q11EdgeS004G010082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G010082P03AtanReduced q11EdgeS004G010082P03AtanRatio q11EdgeS004G010082P03AtanIndex q11EdgeS004G010082P03AtanSeries q11EdgeS004G010082P03AtanShifted
    q11EdgeS004G010082P03AtanIndex_exact q11EdgeS004G010082P03AtanRatio_exact q11EdgeS004G010082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G010082P03AtanSeries.lo = N3.frac (-8792375764685493919431595991635624033004060431687468968410180845176247468654419550920972074900614125169933367177757946133976255249772529345880141331722661231067) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9394515ab38fb374
  have hBridge9 : q11EdgeS004G010082P03AtanSeries.hi = N3.frac (-8792375764544873186970472572540624411659359118261254487236016352676675244564880569789691007280488739008025866645609614327156577598927942295334378157207798187557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63b73f9153f859c7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8792375764685493919431595991635624033004060431687468968410180845176247468654419550920972074900614125169933367177757946133976255249772529345880141331722661231067 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5997972133127049976329074688643547576248966774280253262209977204947626007233925178143201975869763078705790528001832962417196166816769788924636431566124516732442794885286632213 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G010082P03AtanSeries.lo) = N3.frac (5997972133127049976329074688643547576248966774280253262209977204947626007233925178143201975869763078705790528001832962417196166816769788924636431566124516732442794885286632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8792375764544873186970472572540624411659359118261254487236016352676675244564880569789691007280488739008025866645609614327156577598927942295334378157207798187557 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1199594426628092122886812096244549879298758449883469268925876730453465818439213353354599933900152702231709822405613821907368368377395080501367236171875844835780297459574314031 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G010082P03AtanSeries.hi) = N3.frac (1199594426628092122886812096244549879298758449883469268925876730453465818439213353354599933900152702231709822405613821907368368377395080501367236171875844835780297459574314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G010082P03AtanShifted.lo = N3.frac (5997972133127049976329074688643547576248966774280253262209977204947626007233925178143201975869763078705790528001832962417196166816769788924636431566124516732442794885286632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f2ed20c1975998d
  have hBridge21 : q11EdgeS004G010082P03AtanShifted.hi = N3.frac (1199594426628092122886812096244549879298758449883469268925876730453465818439213353354599933900152702231709822405613821907368368377395080501367236171875844835780297459574314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f3f656e78c4bfd7
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5997972133127049976329074688643547576248966774280253262209977204947626007233925178143201975869763078705790528001832962417196166816769788924636431566124516732442794885286632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5997972133127049976329074688643547576248966774280253262209977204947626007233925178143201975869763078705790528001832962417196166816769788924636431566124516732442794885286632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G010082P03AtanSeries.lo) = q11EdgeS004G010082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1199594426628092122886812096244549879298758449883469268925876730453465818439213353354599933900152702231709822405613821907368368377395080501367236171875844835780297459574314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1199594426628092122886812096244549879298758449883469268925876730453465818439213353354599933900152702231709822405613821907368368377395080501367236171875844835780297459574314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G010082P03AtanSeries.hi) = q11EdgeS004G010082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G010082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0fefe2fc833fe4dc : q11EdgeS004G010082P03AtanPositive.lo = N3.frac (3432680169064007263107781629328529812087128112902916042651679734881057612397726977167121255639824768065625542793956796974677474714551338580053518223847143992916686486854888401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_916e021548c312ac : q11EdgeS004G010082P03AtanPositive.hi = N3.frac (17163400845333446953717618879188191735947838104598472897583604442206996073671913904303349145259648555443244748650430308372463893986225278181772436073045131176085716609491100907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P03AtanPositive_exact : atanP q11EdgeS004G010082P03AtanMagnitude = q11EdgeS004G010082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G010082P03AtanMagnitude q11EdgeS004G010082P03AtanReduced q11EdgeS004G010082P03AtanShifted q11EdgeS004G010082P03AtanPositive
    q11EdgeS004G010082P03AtanReduced_exact q11EdgeS004G010082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P03AtanMagnitude = N3.frac (11080282158414887717) (4773482457812500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4773482457812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4773482457812499999 rfl
  have hInt7 : (1 : Int) * 4773482457812500000 < (11080282158414887717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6306799700602387716 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G010082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G010082P03AtanShifted.lo = N3.frac (5997972133127049976329074688643547576248966774280253262209977204947626007233925178143201975869763078705790528001832962417196166816769788924636431566124516732442794885286632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f2ed20c1975998d
  have hBridge24 : q11EdgeS004G010082P03AtanShifted.hi = N3.frac (1199594426628092122886812096244549879298758449883469268925876730453465818439213353354599933900152702231709822405613821907368368377395080501367236171875844835780297459574314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f3f656e78c4bfd7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1199594426628092122886812096244549879298758449883469268925876730453465818439213353354599933900152702231709822405613821907368368377395080501367236171875844835780297459574314031 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3432680169064007263107781629328529812087128112902916042651679734881057612397726977167121255639824768065625542793956796974677474714551338580053518223847143992916686486854888401 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082P03AtanShifted.hi) = N3.frac (3432680169064007263107781629328529812087128112902916042651679734881057612397726977167121255639824768065625542793956796974677474714551338580053518223847143992916686486854888401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5997972133127049976329074688643547576248966774280253262209977204947626007233925178143201975869763078705790528001832962417196166816769788924636431566124516732442794885286632213 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17163400845333446953717618879188191735947838104598472897583604442206996073671913904303349145259648555443244748650430308372463893986225278181772436073045131176085716609491100907 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082P03AtanShifted.lo) = N3.frac (17163400845333446953717618879188191735947838104598472897583604442206996073671913904303349145259648555443244748650430308372463893986225278181772436073045131176085716609491100907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G010082P03AtanPositive.lo = N3.frac (3432680169064007263107781629328529812087128112902916042651679734881057612397726977167121255639824768065625542793956796974677474714551338580053518223847143992916686486854888401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fefe2fc833fe4dc
  have hBridge46 : q11EdgeS004G010082P03AtanPositive.hi = N3.frac (17163400845333446953717618879188191735947838104598472897583604442206996073671913904303349145259648555443244748650430308372463893986225278181772436073045131176085716609491100907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_916e021548c312ac
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3432680169064007263107781629328529812087128112902916042651679734881057612397726977167121255639824768065625542793956796974677474714551338580053518223847143992916686486854888401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3432680169064007263107781629328529812087128112902916042651679734881057612397726977167121255639824768065625542793956796974677474714551338580053518223847143992916686486854888401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082P03AtanShifted.hi) = q11EdgeS004G010082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17163400845333446953717618879188191735947838104598472897583604442206996073671913904303349145259648555443244748650430308372463893986225278181772436073045131176085716609491100907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17163400845333446953717618879188191735947838104598472897583604442206996073671913904303349145259648555443244748650430308372463893986225278181772436073045131176085716609491100907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082P03AtanShifted.lo) = q11EdgeS004G010082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G010082P03AtanValue_exact : atanI q11EdgeS004G010082P03AtanArgument = q11EdgeS004G010082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G010082P03AtanArgument q11EdgeS004G010082P03AtanMagnitude q11EdgeS004G010082P03AtanPositive q11EdgeS004G010082P03AtanValue
    q11EdgeS004G010082P03AtanMagnitude_exact q11EdgeS004G010082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P03AtanArgument = N3.frac (11080282158414887717) (4773482457812500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4773482457812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4773482457812499999 rfl
  have hInt7 : (0 : Int) * 4773482457812500000 ≤ (11080282158414887717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11080282158414887717 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G010082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082P03AtanPositive.lo = N3.frac (3432680169064007263107781629328529812087128112902916042651679734881057612397726977167121255639824768065625542793956796974677474714551338580053518223847143992916686486854888401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fefe2fc833fe4dc
  have hBridge10 : q11EdgeS004G010082P03AtanPositive.hi = N3.frac (17163400845333446953717618879188191735947838104598472897583604442206996073671913904303349145259648555443244748650430308372463893986225278181772436073045131176085716609491100907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_916e021548c312ac
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1279849044992 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3432680169064007263107781629328529812087128112902916042651679734881057612397726977167121255639824768065625542793956796974677474714551338580053518223847143992916686486854888401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1406454645178486207342484127139892743074303293545369556522359658562203695716426719407884216803857545772394798584779627991782489094045481348812702203308880314081172486331826176 rfl
  have hInt13 : (3432680169064007263107781629328529812087128112902916042651679734881057612397726977167121255639824768065625542793956796974677474714551338580053518223847143992916686486854888401 : Int) * 1099511627776 < ((1279849044992 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1542542953475148003352398470732091333157669525734827512323137534955603241464544587086453809372549509404839015145739239980421337328142669252930968301959958085918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G010082P03AtanPositive.lo) = N3.frac (1279849044992) 1099511627776 := root129_rdn_cert (1279849044992 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1279849044994 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17163400845333446953717618879188191735947838104598472897583604442206996073671913904303349145259648555443244748650430308372463893986225278181772436073045131176085716609491100907 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7032437846013469513429014852030035174715505312230976340184177444164523149332802174898432782038254479439488398490808792692830070466553915728830411717220897405000089241839992831 rfl
  have hInt17 : (17163400845333446953717618879188191735947838104598472897583604442206996073671913904303349145259648555443244748650430308372463893986225278181772436073045131176085716609491100907 : Int) * 1099511627776 ≤ (1279849044994 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7712550147254701540045398137329885206444358784170009004043308523424511536572054357573257348843780796446680670161785547168189061644386837279887940809123294594999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G010082P03AtanPositive.hi) = N3.frac (1279849044994) 1099511627776 := root129_rup_cert (1279849044994 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G010082P03AtanValue.lo = N3.frac (1249852583) (1073741824) := rfl
  have hBridge20 : q11EdgeS004G010082P03AtanValue.hi = N3.frac (639924522497) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1279849044992 : Int) * 1073741824 = (1249852583 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G010082P03AtanPositive.lo) = q11EdgeS004G010082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1279849044994 : Int) * 549755813888 = (639924522497 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G010082P03AtanPositive.hi) = q11EdgeS004G010082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G010082P03 : EV := ⟨⟨((35239284117 : Rat) / 1099511627776), ((2202455283 : Rat) / 68719476736)⟩, ⟨((285484764413 : Rat) / 549755813888), ((570969529091 : Rat) / 1099511627776)⟩, ⟨((1249852583 : Rat) / 1073741824), ((639924522497 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G010082P03AtU_exact : edge q11EdgeS004G010082P03U q11EdgeS004G010082Y = q11EdgeS004G010082P03 := by
  refine q11Edge082_exact q11EdgeS004G010082P03U q11EdgeS004G010082Y q11EdgeS004G010082P03LogArgument q11EdgeS004G010082P03AtanArgument q11EdgeS004G010082P03LogValue q11EdgeS004G010082P03AtanValue q11EdgeS004G010082P03
    q11EdgeS004G010082P03LogArgument_exact q11EdgeS004G010082P03AtanArgument_exact q11EdgeS004G010082P03LogValue_exact q11EdgeS004G010082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P03U = N3.frac (33240846475244663151) (21533471716660651250) := rfl
  have hBridge5 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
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
  have hInt17 : 0 < (21533471716660651250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21533471716660651249 rfl
  have hInt18 : (0 : Int) * 21533471716660651250 ≤ (33240846475244663151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33240846475244663151 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G010082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17226777373328521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17226777373328520 rfl
  have hInt22 : (0 : Int) * 17226777373328521 ≤ (11456357898750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11456357898750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G010082P03LogValue.lo = N3.frac (285484764413) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G010082P03LogValue.hi = N3.frac (570969529091) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (285484764413 : Int) * (549755813888 : Int) = (285484764413 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P03LogValue.lo) = N3.frac (285484764413) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (570969529091 : Int) * (1099511627776 : Int) = (570969529091 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P03LogValue.hi) = N3.frac (570969529091) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G010082P03AtanValue.lo = N3.frac (1249852583) (1073741824) := rfl
  have hBridge37 : q11EdgeS004G010082P03AtanValue.hi = N3.frac (639924522497) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((285484764413 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-264271049475 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P03LogValue.lo) - (1 : Rat)) = N3.frac (-264271049475) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (21533471716660651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (473526050777080194297914982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33240846475244663151 : Int) * (-264271049475 : Int) * (473526050777080194297914982400 : Int) = (-351383735338010469532305215829 : Int) * 21533471716660651250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P03LogValue.lo) - (1 : Rat))) = N3.frac (-351383735338010469532305215829) (473526050777080194297914982400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1156069459904980943110144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11456357898750000 : Int) * (1249852583 : Int) * (1156069459904980943110144 : Int) = (894922406970321248203125 : Int) * 17226777373328521 * 1073741824 := rfl
  have hBridge52 : (q11EdgeS004G010082Y * q11EdgeS004G010082P03AtanValue.lo) = N3.frac (894922406970321248203125) (1156069459904980943110144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (473526050777080194297914982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1156069459904980943110144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (473526050777080194297914982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-351383735338010469532305215829 : Int) * 1156069459904980943110144 + (894922406970321248203125 : Int) * 473526050777080194297914982400) * (473526050777080194297914982400 : Int) = (15176482557033113731694784171 : Int) * 473526050777080194297914982400 * 1156069459904980943110144 := rfl
  have hBridge57 : ((q11EdgeS004G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P03AtanValue.lo)) = N3.frac (15176482557033113731694784171) (473526050777080194297914982400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((570969529091 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-528542098685 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P03LogValue.hi) - (1 : Rat)) = N3.frac (-528542098685) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (21533471716660651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4735260507770801942979149824000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (33240846475244663151 : Int) * (-528542098685 : Int) * (4735260507770801942979149824000 : Int) = (-3513837351618339832135085011287 : Int) * 21533471716660651250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P03LogValue.hi) - (1 : Rat))) = N3.frac (-3513837351618339832135085011287) (4735260507770801942979149824000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (591907563471350242872393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11456357898750000 : Int) * (639924522497 : Int) * (591907563471350242872393728 : Int) = (458200272369520501448671875 : Int) * 17226777373328521 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G010082Y * q11EdgeS004G010082P03AtanValue.hi) = N3.frac (458200272369520501448671875) (591907563471350242872393728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4735260507770801942979149824000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (591907563471350242872393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (278544735751223643704655872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3513837351618339832135085011287 : Int) * 591907563471350242872393728 + (458200272369520501448671875 : Int) * 4735260507770801942979149824000) * (278544735751223643704655872000 : Int) = (8927342784577892909075881689 : Int) * 4735260507770801942979149824000 * 591907563471350242872393728 := rfl
  have hBridge77 : ((q11EdgeS004G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P03AtanValue.hi)) = N3.frac (8927342784577892909075881689) (278544735751223643704655872000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (473526050777080194297914982400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (35239284117 : Int) * 473526050777080194297914982400 ≤ (15176482557033113731694784171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63052037711680461560554192896 rfl
  have hInt80 : (15176482557033113731694784171 : Int) * 1099511627776 < ((35239284117 : Int)+1) * 473526050777080194297914982400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410474013065399732737360789503 rfl
  have hBridge81 : (rdn ((q11EdgeS004G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P03AtanValue.lo))) = N3.frac (35239284117) 1099511627776 := root129_rdn_cert (35239284117 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (278544735751223643704655872000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((35239284528 : Int)-1) * 278544735751223643704655872000 < (8927342784577892909075881689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150168472604190011745489649663 rfl
  have hInt84 : (8927342784577892909075881689 : Int) * 1099511627776 ≤ (35239284528 : Int) * 278544735751223643704655872000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128376263147033631959166222336 rfl
  have hBridge85 : (rup ((q11EdgeS004G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P03AtanValue.hi))) = N3.frac (35239284528) 1099511627776 := root129_rup_cert (35239284528 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G010082P03.g.lo = N3.frac (35239284117) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (35239284117 : Int) * 1099511627776 = (35239284117 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P03AtanValue.lo))) = q11EdgeS004G010082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G010082P03.g.hi = N3.frac (2202455283) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (35239284528 : Int) * 68719476736 = (2202455283 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P03AtanValue.hi))) = q11EdgeS004G010082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G010082P03.l.lo = N3.frac (285484764413) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (285484764413 : Int) * 549755813888 = (285484764413 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P03LogValue.lo) = q11EdgeS004G010082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G010082P03.l.hi = N3.frac (570969529091) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (570969529091 : Int) * 1099511627776 = (570969529091 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P03LogValue.hi) = q11EdgeS004G010082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G010082P03.a.lo = N3.frac (1249852583) (1073741824) := rfl
  have hInt107 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1249852583 : Int) * 1073741824 = (1249852583 : Int) * 1073741824 := rfl
  have hBridge110 : q11EdgeS004G010082P03AtanValue.lo = q11EdgeS004G010082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G010082P03.a.hi = N3.frac (639924522497) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (639924522497 : Int) * 549755813888 = (639924522497 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G010082P03AtanValue.hi = q11EdgeS004G010082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G010082P03_exact : edge (q11EdgeS004G010082X - pinnedEdge 3) q11EdgeS004G010082Y = q11EdgeS004G010082P03 := by
  rw [q11EdgeS004G010082P03U_exact]
  exact q11EdgeS004G010082P03AtU_exact

end Li2Lean.P0.Q11Data
end
