/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G002.Coordinates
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
def q11EdgeS000G002082P03U : Rat := ((556686609314124452751 : Rat) / 312501148975587651250)
def q11EdgeS000G002082P03LogArgument : Rat := ((309901863909306384510583057034115231468001 : Rat) / 97656968111062426932268535271491626562500)
def q11EdgeS000G002082P03AtanArgument : Rat := ((556686609314124452751 : Rat) / 1372195193750000000)
theorem q11EdgeS000G002082P03U_exact : q11EdgeS000G002082X - pinnedEdge 3 = q11EdgeS000G002082P03U := by
  have hBridge1 : q11EdgeS000G002082X = N3.frac (3007999309695466939129) (1250004595902350605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312501148975587651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999309695466939129 : Int) * 32 - (20 : Int) * 1250004595902350605000) * (312501148975587651250 : Int) = (556686609314124452751 : Int) * 1250004595902350605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G002082X - pinnedEdge 3) = N3.frac (556686609314124452751) (312501148975587651250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G002082P03U = N3.frac (556686609314124452751) (312501148975587651250) := rfl
  have hInt9 : (312501148975587651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312501148975587651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (556686609314124452751 : Int) * 312501148975587651250 = (556686609314124452751 : Int) * 312501148975587651250 := rfl
  have hBridge12 : (q11EdgeS000G002082X - pinnedEdge 3) = q11EdgeS000G002082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G002082P03LogArgument_exact : q11EdgeS000G002082P03U ^ 2 + q11EdgeS000G002082Y ^ 2 = q11EdgeS000G002082P03LogArgument := by
  have hBridge1 : q11EdgeS000G002082P03U = N3.frac (556686609314124452751) (312501148975587651250) := rfl
  have hInt2 : (312501148975587651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312501148975587651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97656968111062426932268535271491626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556686609314124452751 : Int) * (556686609314124452751 : Int) * (97656968111062426932268535271491626562500 : Int) = (309899980989656633910543994534115231468001 : Int) * 312501148975587651250 * 312501148975587651250 := rfl
  have hBridge6 : (q11EdgeS000G002082P03U * q11EdgeS000G002082P03U) = N3.frac (309899980989656633910543994534115231468001) (97656968111062426932268535271491626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P03U ^ 2) = (q11EdgeS000G002082P03U * q11EdgeS000G002082P03U) := pow_two q11EdgeS000G002082P03U
  have hBridge8 : (q11EdgeS000G002082P03U ^ 2) = N3.frac (309899980989656633910543994534115231468001) (97656968111062426932268535271491626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt10 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1097756155000000 : Int) * (1097756155000000 : Int) * (62500459591079953236651862573754641 : Int) = (1205068575840384025000000000000 : Int) * 250000919180470121 * 250000919180470121 := rfl
  have hBridge14 : (q11EdgeS000G002082Y * q11EdgeS000G002082Y) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G002082Y ^ 2) = (q11EdgeS000G002082Y * q11EdgeS000G002082Y) := pow_two q11EdgeS000G002082Y
  have hBridge16 : (q11EdgeS000G002082Y ^ 2) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := hBridge15.trans hBridge14
  have hInt17 : (97656968111062426932268535271491626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97656968111062426932268535271491626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((309899980989656633910543994534115231468001 : Int) * 62500459591079953236651862573754641 + (1205068575840384025000000000000 : Int) * 97656968111062426932268535271491626562500) * (97656968111062426932268535271491626562500 : Int) = (309901863909306384510583057034115231468001 : Int) * 97656968111062426932268535271491626562500 * 62500459591079953236651862573754641 := rfl
  have hBridge21 : ((q11EdgeS000G002082P03U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = N3.frac (309901863909306384510583057034115231468001) (97656968111062426932268535271491626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G002082P03LogArgument = N3.frac (309901863909306384510583057034115231468001) (97656968111062426932268535271491626562500) := rfl
  have hInt23 : (97656968111062426932268535271491626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97656968111062426932268535271491626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (309901863909306384510583057034115231468001 : Int) * 97656968111062426932268535271491626562500 = (309901863909306384510583057034115231468001 : Int) * 97656968111062426932268535271491626562500 := rfl
  have hBridge26 : ((q11EdgeS000G002082P03U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = q11EdgeS000G002082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G002082P03AtanArgument_exact : q11EdgeS000G002082P03U / q11EdgeS000G002082Y = q11EdgeS000G002082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G002082P03U = N3.frac (556686609314124452751) (312501148975587651250) := rfl
  have hBridge2 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt3 : (312501148975587651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1372195193750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097756155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (556686609314124452751 : Int) * 250000919180470121 * (1372195193750000000 : Int) = (556686609314124452751 : Int) * 312501148975587651250 * (1097756155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G002082P03U / q11EdgeS000G002082Y) = N3.frac (556686609314124452751) (1372195193750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G002082P03AtanArgument = N3.frac (556686609314124452751) (1372195193750000000) := rfl
  have hInt10 : (1372195193750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1372195193750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (556686609314124452751 : Int) * 1372195193750000000 = (556686609314124452751 : Int) * 1372195193750000000 := rfl
  have hBridge13 : (q11EdgeS000G002082P03U / q11EdgeS000G002082Y) = q11EdgeS000G002082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G002082P03LogK : Int := 2
def q11EdgeS000G002082P03LogDown : Rat := ((436144892459 : Rat) / 549755813888)
def q11EdgeS000G002082P03LogUp : Rat := ((872289784919 : Rat) / 1099511627776)
def q11EdgeS000G002082P03LogY : Rat := ((-113610921429 : Rat) / 985900706347)
theorem q11EdgeS000G002082P03LogK_exact : logRed q11EdgeS000G002082P03LogArgument = q11EdgeS000G002082P03LogK := by
  have hBridge1 : q11EdgeS000G002082P03LogArgument = N3.frac (309901863909306384510583057034115231468001) (97656968111062426932268535271491626562500) := rfl
  have hInt2 : (97656968111062426932268535271491626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3862236434135886845795103642740136282001 : Int) * 309901863909306384510583057034115231468001 + (-12256311996456091296555052973143566937500 : Int) * 97656968111062426932268535271491626562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G002082P03LogArgument.num = (309901863909306384510583057034115231468001 : Int) ∧ q11EdgeS000G002082P03LogArgument.den = (97656968111062426932268535271491626562500 : Nat) := N3.canonical hInt2 (3862236434135886845795103642740136282001) (-12256311996456091296555052973143566937500) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 309901863909306384510583057034115231468001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (309901863909306384510583057034115231468001 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 309901863909306384510583057034115231468001 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97656968111062426932268535271491626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97656968111062426932268535271491626562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97656968111062426932268535271491626562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97656968111062426932268535271491626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195313936222124853864537070542983253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (309901863909306384510583057034115231468001 : Int) * 1 * (195313936222124853864537070542983253125000 : Int) = (309901863909306384510583057034115231468001 : Int) * 97656968111062426932268535271491626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G002082P03LogArgument / pow2z (1 : Int)) = N3.frac (309901863909306384510583057034115231468001) (195313936222124853864537070542983253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195313936222124853864537070542983253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195313936222124853864537070542983253124999 rfl
  have hInt41 : (4 : Int) * 195313936222124853864537070542983253125000 < (309901863909306384510583057034115231468001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148449846839419738073600888930412681904002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G002082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G002082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G002082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 309901863909306384510583057034115231468001 : Int) - (Nat.log2 97656968111062426932268535271491626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G002082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G002082P03LogDown_exact : rdn (q11EdgeS000G002082P03LogArgument / pow2z q11EdgeS000G002082P03LogK) = q11EdgeS000G002082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G002082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G002082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P03LogArgument = N3.frac (309901863909306384510583057034115231468001) (97656968111062426932268535271491626562500) := rfl
  have hInt10 : (97656968111062426932268535271491626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390627872444249707729074141085966506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309901863909306384510583057034115231468001 : Int) * 1 * (390627872444249707729074141085966506250000 : Int) = (309901863909306384510583057034115231468001 : Int) * 97656968111062426932268535271491626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P03LogArgument / pow2z q11EdgeS000G002082P03LogK) = N3.frac (309901863909306384510583057034115231468001) (390627872444249707729074141085966506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390627872444249707729074141085966506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872289784918 : Int) * 390627872444249707729074141085966506250000 ≤ (309901863909306384510583057034115231468001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 367373167462085395272974230372394829295776 rfl
  have hInt18 : (309901863909306384510583057034115231468001 : Int) * 1099511627776 < ((872289784918 : Int)+1) * 390627872444249707729074141085966506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23254704982164312456099910713571676954223 rfl
  have hBridge19 : (rdn (q11EdgeS000G002082P03LogArgument / pow2z q11EdgeS000G002082P03LogK)) = N3.frac (872289784918) 1099511627776 := root129_rdn_cert (872289784918 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082P03LogDown = N3.frac (436144892459) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872289784918 : Int) * 549755813888 = (436144892459 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G002082P03LogArgument / pow2z q11EdgeS000G002082P03LogK)) = q11EdgeS000G002082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082P03LogUp_exact : rup (q11EdgeS000G002082P03LogArgument / pow2z q11EdgeS000G002082P03LogK) = q11EdgeS000G002082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G002082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G002082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P03LogArgument = N3.frac (309901863909306384510583057034115231468001) (97656968111062426932268535271491626562500) := rfl
  have hInt10 : (97656968111062426932268535271491626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390627872444249707729074141085966506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309901863909306384510583057034115231468001 : Int) * 1 * (390627872444249707729074141085966506250000 : Int) = (309901863909306384510583057034115231468001 : Int) * 97656968111062426932268535271491626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P03LogArgument / pow2z q11EdgeS000G002082P03LogK) = N3.frac (309901863909306384510583057034115231468001) (390627872444249707729074141085966506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390627872444249707729074141085966506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872289784919 : Int)-1) * 390627872444249707729074141085966506250000 < (309901863909306384510583057034115231468001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367373167462085395272974230372394829295775 rfl
  have hInt18 : (309901863909306384510583057034115231468001 : Int) * 1099511627776 ≤ (872289784919 : Int) * 390627872444249707729074141085966506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23254704982164312456099910713571676954224 rfl
  have hBridge19 : (rup (q11EdgeS000G002082P03LogArgument / pow2z q11EdgeS000G002082P03LogK)) = N3.frac (872289784919) 1099511627776 := root129_rup_cert (872289784919 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082P03LogUp = N3.frac (872289784919) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872289784919 : Int) * 1099511627776 = (872289784919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G002082P03LogArgument / pow2z q11EdgeS000G002082P03LogK)) = q11EdgeS000G002082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082P03LogY_exact : logCoordinate q11EdgeS000G002082P03LogDown = q11EdgeS000G002082P03LogY := by
  have hBridge1 : q11EdgeS000G002082P03LogDown = N3.frac (436144892459) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((436144892459 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-113610921429 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G002082P03LogDown - (1 : Rat)) = N3.frac (-113610921429) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((436144892459 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (985900706347 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G002082P03LogDown + (1 : Rat)) = N3.frac (985900706347) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-113610921429 : Int) * 549755813888 * (985900706347 : Int) = (-113610921429 : Int) * 549755813888 * (985900706347 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G002082P03LogDown - (1 : Rat)) / (q11EdgeS000G002082P03LogDown + (1 : Rat))) = N3.frac (-113610921429) (985900706347) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G002082P03LogDown = ((q11EdgeS000G002082P03LogDown - (1 : Rat)) / (q11EdgeS000G002082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G002082P03LogDown = N3.frac (-113610921429) (985900706347) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G002082P03LogY = N3.frac (-113610921429) (985900706347) := rfl
  have hInt23 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-113610921429 : Int) * 985900706347 = (-113610921429 : Int) * 985900706347 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G002082P03LogDown = q11EdgeS000G002082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G002082P03LogH0 : Rat := ((335525884191503748759861177564764971532252461630480397757516782410877180669840271402364653519748284264176586570252029425708 : Rat) / 334035409813554047295303984255501004286641637226495728664831571928909287004328647618089472496878368932109427924420282403865)
def q11EdgeS000G002082P03LogH1 : Rat := ((346422112000521269298207870927278937361810279987096360875032958661517837781099260298354070174656769 : Rat) / 1030973272000542675214372646685147776418881615647826802207938635669056550181742283456068792133889955)
def q11EdgeS000G002082P03LogH2 : Rat := ((71389171739209035619317349739774409840051465440645034686750429037855648608 : Rat) / 353557289753861352203292486828014415020527065477448078128070776815993522665)
def q11EdgeS000G002082P03LogH3 : Rat := ((10501132856108782527814793866656750034122501950215 : Rat) / 72748398353064234771507218469565417519833251704637)
def q11EdgeS000G002082P03LogH4 : Rat := ((10808169203742166489546868 : Rat) / 96228020074775839082356491)
def q11EdgeS000G002082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082P03LogP1 : Rat := ((12907441467946411402041 : Rat) / 972000202775513526084409)
def q11EdgeS000G002082P03LogP2 : Rat := ((166602045248462611640986918210207211338965681 : Rat) / 944784394195639412616976863241109318439392879281)
def q11EdgeS000G002082P03LogP3 : Rat := ((2150406147484690706720487087393880899303260225069733330049992354921 : Rat) / 918330622737302213515045420332504974079291079162202800332651368353229929)
def q11EdgeS000G002082P03LogP4 : Rat := ((27756241480970783472592122167596410607205031756070597400569784042826897970349114895793761 : Rat) / 892617551515621363821967659467660412483880186708075153426786697548966710114062583078847439076961)
def q11EdgeS000G002082P03LogP5 : Rat := ((358262062285816605425007937051617975028963350801161496108189542380468506173694695769900737686058957961590466201 : Rat) / 867624441074166356611179179884418192952315940848040853674887199815348797413840643163868759732151607615868643959533201049)
def q11EdgeS000G002082P03LogP6 : Rat := ((4624246599139949359485944368313060618719986919688858099045137389760429917300365808360657533379603730881105801218865669410547232916241 : Rat) / 843331132657081285222111488478587105007272519541978501478226429424237504185621431202571368584165361007195767263114281922478662325557126741345041)
theorem q11EdgeS000G002082P03LogH6_exact : hsum (q11EdgeS000G002082P03LogY ^ 2) 6 0 = q11EdgeS000G002082P03LogH6 := by
  have hBridge1 : q11EdgeS000G002082P03LogY = N3.frac (-113610921429) (985900706347) := rfl
  have hInt2 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113610921429 : Int) * (-113610921429 : Int) * (972000202775513526084409 : Int) = (12907441467946411402041 : Int) * 985900706347 * 985900706347 := rfl
  have hBridge6 : (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) = N3.frac (12907441467946411402041) (972000202775513526084409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P03LogY ^ 2) = (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) := pow_two q11EdgeS000G002082P03LogY
  have hBridge8 : (q11EdgeS000G002082P03LogY ^ 2) = N3.frac (12907441467946411402041) (972000202775513526084409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G002082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G002082P03LogH5_exact : hsum (q11EdgeS000G002082P03LogY ^ 2) 5 1 = q11EdgeS000G002082P03LogH5 := by
  have hBridge1 : q11EdgeS000G002082P03LogY = N3.frac (-113610921429) (985900706347) := rfl
  have hInt2 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113610921429 : Int) * (-113610921429 : Int) * (972000202775513526084409 : Int) = (12907441467946411402041 : Int) * 985900706347 * 985900706347 := rfl
  have hBridge6 : (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) = N3.frac (12907441467946411402041) (972000202775513526084409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P03LogY ^ 2) = (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) := pow_two q11EdgeS000G002082P03LogY
  have hBridge8 : (q11EdgeS000G002082P03LogY ^ 2) = N3.frac (12907441467946411402041) (972000202775513526084409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12907441467946411402041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 972000202775513526084409 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G002082P03LogY ^ 2) * q11EdgeS000G002082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082P03LogY ^ 2) * q11EdgeS000G002082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082P03LogY ^ 2) * q11EdgeS000G002082P03LogH6)) = q11EdgeS000G002082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P03LogY ^ 2) 5 0 q11EdgeS000G002082P03LogH6 q11EdgeS000G002082P03LogH5 q11EdgeS000G002082P03LogH6_exact hBridge32
theorem q11EdgeS000G002082P03LogH4_exact : hsum (q11EdgeS000G002082P03LogY ^ 2) 4 2 = q11EdgeS000G002082P03LogH4 := by
  have hBridge1 : q11EdgeS000G002082P03LogY = N3.frac (-113610921429) (985900706347) := rfl
  have hInt2 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113610921429 : Int) * (-113610921429 : Int) * (972000202775513526084409 : Int) = (12907441467946411402041 : Int) * 985900706347 * 985900706347 := rfl
  have hBridge6 : (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) = N3.frac (12907441467946411402041) (972000202775513526084409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P03LogY ^ 2) = (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) := pow_two q11EdgeS000G002082P03LogY
  have hBridge8 : (q11EdgeS000G002082P03LogY ^ 2) = N3.frac (12907441467946411402041) (972000202775513526084409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P03LogH4 = N3.frac (10808169203742166489546868) (96228020074775839082356491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10692002230530648786928499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12907441467946411402041 : Int) * (1 : Int) * (10692002230530648786928499 : Int) = (12907441467946411402041 : Int) * 972000202775513526084409 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G002082P03LogY ^ 2) * q11EdgeS000G002082P03LogH5) = N3.frac (12907441467946411402041) (10692002230530648786928499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10692002230530648786928499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96228020074775839082356491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10692002230530648786928499 + (12907441467946411402041 : Int) * 9) * (96228020074775839082356491 : Int) = (10808169203742166489546868 : Int) * 9 * 10692002230530648786928499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082P03LogY ^ 2) * q11EdgeS000G002082P03LogH5)) = N3.frac (10808169203742166489546868) (96228020074775839082356491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96228020074775839082356491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96228020074775839082356491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10808169203742166489546868 : Int) * 96228020074775839082356491 = (10808169203742166489546868 : Int) * 96228020074775839082356491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082P03LogY ^ 2) * q11EdgeS000G002082P03LogH5)) = q11EdgeS000G002082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P03LogY ^ 2) 4 1 q11EdgeS000G002082P03LogH5 q11EdgeS000G002082P03LogH4 q11EdgeS000G002082P03LogH5_exact hBridge32
theorem q11EdgeS000G002082P03LogH3_exact : hsum (q11EdgeS000G002082P03LogY ^ 2) 3 3 = q11EdgeS000G002082P03LogH3 := by
  have hBridge1 : q11EdgeS000G002082P03LogY = N3.frac (-113610921429) (985900706347) := rfl
  have hInt2 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113610921429 : Int) * (-113610921429 : Int) * (972000202775513526084409 : Int) = (12907441467946411402041 : Int) * 985900706347 * 985900706347 := rfl
  have hBridge6 : (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) = N3.frac (12907441467946411402041) (972000202775513526084409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P03LogY ^ 2) = (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) := pow_two q11EdgeS000G002082P03LogY
  have hBridge8 : (q11EdgeS000G002082P03LogY ^ 2) = N3.frac (12907441467946411402041) (972000202775513526084409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P03LogH3 = N3.frac (10501132856108782527814793866656750034122501950215) (72748398353064234771507218469565417519833251704637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P03LogH4 = N3.frac (10808169203742166489546868) (96228020074775839082356491) := rfl
  have hInt19 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96228020074775839082356491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10392628336152033538786745495652202502833321672091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12907441467946411402041 : Int) * (10808169203742166489546868 : Int) * (10392628336152033538786745495652202502833321672091 : Int) = (15500645708106998432578338714935361612740039732 : Int) * 972000202775513526084409 * 96228020074775839082356491 := rfl
  have hBridge23 : ((q11EdgeS000G002082P03LogY ^ 2) * q11EdgeS000G002082P03LogH4) = N3.frac (15500645708106998432578338714935361612740039732) (10392628336152033538786745495652202502833321672091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10392628336152033538786745495652202502833321672091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72748398353064234771507218469565417519833251704637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10392628336152033538786745495652202502833321672091 + (15500645708106998432578338714935361612740039732 : Int) * 7) * (72748398353064234771507218469565417519833251704637 : Int) = (10501132856108782527814793866656750034122501950215 : Int) * 7 * 10392628336152033538786745495652202502833321672091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082P03LogY ^ 2) * q11EdgeS000G002082P03LogH4)) = N3.frac (10501132856108782527814793866656750034122501950215) (72748398353064234771507218469565417519833251704637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72748398353064234771507218469565417519833251704637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72748398353064234771507218469565417519833251704637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10501132856108782527814793866656750034122501950215 : Int) * 72748398353064234771507218469565417519833251704637 = (10501132856108782527814793866656750034122501950215 : Int) * 72748398353064234771507218469565417519833251704637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082P03LogY ^ 2) * q11EdgeS000G002082P03LogH4)) = q11EdgeS000G002082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P03LogY ^ 2) 3 2 q11EdgeS000G002082P03LogH4 q11EdgeS000G002082P03LogH3 q11EdgeS000G002082P03LogH4_exact hBridge32
theorem q11EdgeS000G002082P03LogH2_exact : hsum (q11EdgeS000G002082P03LogY ^ 2) 2 4 = q11EdgeS000G002082P03LogH2 := by
  have hBridge1 : q11EdgeS000G002082P03LogY = N3.frac (-113610921429) (985900706347) := rfl
  have hInt2 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113610921429 : Int) * (-113610921429 : Int) * (972000202775513526084409 : Int) = (12907441467946411402041 : Int) * 985900706347 * 985900706347 := rfl
  have hBridge6 : (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) = N3.frac (12907441467946411402041) (972000202775513526084409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P03LogY ^ 2) = (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) := pow_two q11EdgeS000G002082P03LogY
  have hBridge8 : (q11EdgeS000G002082P03LogY ^ 2) = N3.frac (12907441467946411402041) (972000202775513526084409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P03LogH2 = N3.frac (71389171739209035619317349739774409840051465440645034686750429037855648608) (353557289753861352203292486828014415020527065477448078128070776815993522665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P03LogH3 = N3.frac (10501132856108782527814793866656750034122501950215) (72748398353064234771507218469565417519833251704637) := rfl
  have hInt19 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72748398353064234771507218469565417519833251704637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70711457950772270440658497365602883004105413095489615625614155363198704533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12907441467946411402041 : Int) * (10501132856108782527814793866656750034122501950215 : Int) * (70711457950772270440658497365602883004105413095489615625614155363198704533 : Int) = (135542757687353035731770474834305367189210469031083812227254734931388815 : Int) * 972000202775513526084409 * 72748398353064234771507218469565417519833251704637 := rfl
  have hBridge23 : ((q11EdgeS000G002082P03LogY ^ 2) * q11EdgeS000G002082P03LogH3) = N3.frac (135542757687353035731770474834305367189210469031083812227254734931388815) (70711457950772270440658497365602883004105413095489615625614155363198704533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70711457950772270440658497365602883004105413095489615625614155363198704533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353557289753861352203292486828014415020527065477448078128070776815993522665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70711457950772270440658497365602883004105413095489615625614155363198704533 + (135542757687353035731770474834305367189210469031083812227254734931388815 : Int) * 5) * (353557289753861352203292486828014415020527065477448078128070776815993522665 : Int) = (71389171739209035619317349739774409840051465440645034686750429037855648608 : Int) * 5 * 70711457950772270440658497365602883004105413095489615625614155363198704533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082P03LogY ^ 2) * q11EdgeS000G002082P03LogH3)) = N3.frac (71389171739209035619317349739774409840051465440645034686750429037855648608) (353557289753861352203292486828014415020527065477448078128070776815993522665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353557289753861352203292486828014415020527065477448078128070776815993522665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353557289753861352203292486828014415020527065477448078128070776815993522665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71389171739209035619317349739774409840051465440645034686750429037855648608 : Int) * 353557289753861352203292486828014415020527065477448078128070776815993522665 = (71389171739209035619317349739774409840051465440645034686750429037855648608 : Int) * 353557289753861352203292486828014415020527065477448078128070776815993522665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082P03LogY ^ 2) * q11EdgeS000G002082P03LogH3)) = q11EdgeS000G002082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P03LogY ^ 2) 2 3 q11EdgeS000G002082P03LogH3 q11EdgeS000G002082P03LogH2 q11EdgeS000G002082P03LogH3_exact hBridge32
theorem q11EdgeS000G002082P03LogH1_exact : hsum (q11EdgeS000G002082P03LogY ^ 2) 1 5 = q11EdgeS000G002082P03LogH1 := by
  have hBridge1 : q11EdgeS000G002082P03LogY = N3.frac (-113610921429) (985900706347) := rfl
  have hInt2 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113610921429 : Int) * (-113610921429 : Int) * (972000202775513526084409 : Int) = (12907441467946411402041 : Int) * 985900706347 * 985900706347 := rfl
  have hBridge6 : (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) = N3.frac (12907441467946411402041) (972000202775513526084409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P03LogY ^ 2) = (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) := pow_two q11EdgeS000G002082P03LogY
  have hBridge8 : (q11EdgeS000G002082P03LogY ^ 2) = N3.frac (12907441467946411402041) (972000202775513526084409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P03LogH1 = N3.frac (346422112000521269298207870927278937361810279987096360875032958661517837781099260298354070174656769) (1030973272000542675214372646685147776418881615647826802207938635669056550181742283456068792133889955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P03LogH2 = N3.frac (71389171739209035619317349739774409840051465440645034686750429037855648608) (353557289753861352203292486828014415020527065477448078128070776815993522665) := rfl
  have hInt19 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353557289753861352203292486828014415020527065477448078128070776815993522665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (343657757333514225071457548895049258806293871882608934069312878556352183393914094485356264044629985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12907441467946411402041 : Int) * (71389171739209035619317349739774409840051465440645034686750429037855648608 : Int) * (343657757333514225071457548895049258806293871882608934069312878556352183393914094485356264044629985 : Int) = (921451555669014742250107344076559518505469368162475601906693368388551462395055270999268710008928 : Int) * 972000202775513526084409 * 353557289753861352203292486828014415020527065477448078128070776815993522665 := rfl
  have hBridge23 : ((q11EdgeS000G002082P03LogY ^ 2) * q11EdgeS000G002082P03LogH2) = N3.frac (921451555669014742250107344076559518505469368162475601906693368388551462395055270999268710008928) (343657757333514225071457548895049258806293871882608934069312878556352183393914094485356264044629985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (343657757333514225071457548895049258806293871882608934069312878556352183393914094485356264044629985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1030973272000542675214372646685147776418881615647826802207938635669056550181742283456068792133889955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 343657757333514225071457548895049258806293871882608934069312878556352183393914094485356264044629985 + (921451555669014742250107344076559518505469368162475601906693368388551462395055270999268710008928 : Int) * 3) * (1030973272000542675214372646685147776418881615647826802207938635669056550181742283456068792133889955 : Int) = (346422112000521269298207870927278937361810279987096360875032958661517837781099260298354070174656769 : Int) * 3 * 343657757333514225071457548895049258806293871882608934069312878556352183393914094485356264044629985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082P03LogY ^ 2) * q11EdgeS000G002082P03LogH2)) = N3.frac (346422112000521269298207870927278937361810279987096360875032958661517837781099260298354070174656769) (1030973272000542675214372646685147776418881615647826802207938635669056550181742283456068792133889955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1030973272000542675214372646685147776418881615647826802207938635669056550181742283456068792133889955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1030973272000542675214372646685147776418881615647826802207938635669056550181742283456068792133889955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (346422112000521269298207870927278937361810279987096360875032958661517837781099260298354070174656769 : Int) * 1030973272000542675214372646685147776418881615647826802207938635669056550181742283456068792133889955 = (346422112000521269298207870927278937361810279987096360875032958661517837781099260298354070174656769 : Int) * 1030973272000542675214372646685147776418881615647826802207938635669056550181742283456068792133889955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082P03LogY ^ 2) * q11EdgeS000G002082P03LogH2)) = q11EdgeS000G002082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P03LogY ^ 2) 1 4 q11EdgeS000G002082P03LogH2 q11EdgeS000G002082P03LogH1 q11EdgeS000G002082P03LogH2_exact hBridge32
theorem q11EdgeS000G002082P03LogH0_exact : hsum (q11EdgeS000G002082P03LogY ^ 2) 0 6 = q11EdgeS000G002082P03LogH0 := by
  have hBridge1 : q11EdgeS000G002082P03LogY = N3.frac (-113610921429) (985900706347) := rfl
  have hInt2 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113610921429 : Int) * (-113610921429 : Int) * (972000202775513526084409 : Int) = (12907441467946411402041 : Int) * 985900706347 * 985900706347 := rfl
  have hBridge6 : (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) = N3.frac (12907441467946411402041) (972000202775513526084409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P03LogY ^ 2) = (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) := pow_two q11EdgeS000G002082P03LogY
  have hBridge8 : (q11EdgeS000G002082P03LogY ^ 2) = N3.frac (12907441467946411402041) (972000202775513526084409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P03LogH0 = N3.frac (335525884191503748759861177564764971532252461630480397757516782410877180669840271402364653519748284264176586570252029425708) (334035409813554047295303984255501004286641637226495728664831571928909287004328647618089472496878368932109427924420282403865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P03LogH1 = N3.frac (346422112000521269298207870927278937361810279987096360875032958661517837781099260298354070174656769) (1030973272000542675214372646685147776418881615647826802207938635669056550181742283456068792133889955) := rfl
  have hInt19 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1030973272000542675214372646685147776418881615647826802207938635669056550181742283456068792133889955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (334035409813554047295303984255501004286641637226495728664831571928909287004328647618089472496878368932109427924420282403865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12907441467946411402041 : Int) * (346422112000521269298207870927278937361810279987096360875032958661517837781099260298354070174656769 : Int) * (334035409813554047295303984255501004286641637226495728664831571928909287004328647618089472496878368932109427924420282403865 : Int) = (1490474377949701464557193309263967245610824403984669092685210481967893665511623784275181022869915332067158645831747021843 : Int) * 972000202775513526084409 * 1030973272000542675214372646685147776418881615647826802207938635669056550181742283456068792133889955 := rfl
  have hBridge23 : ((q11EdgeS000G002082P03LogY ^ 2) * q11EdgeS000G002082P03LogH1) = N3.frac (1490474377949701464557193309263967245610824403984669092685210481967893665511623784275181022869915332067158645831747021843) (334035409813554047295303984255501004286641637226495728664831571928909287004328647618089472496878368932109427924420282403865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (334035409813554047295303984255501004286641637226495728664831571928909287004328647618089472496878368932109427924420282403865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (334035409813554047295303984255501004286641637226495728664831571928909287004328647618089472496878368932109427924420282403865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 334035409813554047295303984255501004286641637226495728664831571928909287004328647618089472496878368932109427924420282403865 + (1490474377949701464557193309263967245610824403984669092685210481967893665511623784275181022869915332067158645831747021843 : Int) * 1) * (334035409813554047295303984255501004286641637226495728664831571928909287004328647618089472496878368932109427924420282403865 : Int) = (335525884191503748759861177564764971532252461630480397757516782410877180669840271402364653519748284264176586570252029425708 : Int) * 1 * 334035409813554047295303984255501004286641637226495728664831571928909287004328647618089472496878368932109427924420282403865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082P03LogY ^ 2) * q11EdgeS000G002082P03LogH1)) = N3.frac (335525884191503748759861177564764971532252461630480397757516782410877180669840271402364653519748284264176586570252029425708) (334035409813554047295303984255501004286641637226495728664831571928909287004328647618089472496878368932109427924420282403865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (334035409813554047295303984255501004286641637226495728664831571928909287004328647618089472496878368932109427924420282403865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (334035409813554047295303984255501004286641637226495728664831571928909287004328647618089472496878368932109427924420282403865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (335525884191503748759861177564764971532252461630480397757516782410877180669840271402364653519748284264176586570252029425708 : Int) * 334035409813554047295303984255501004286641637226495728664831571928909287004328647618089472496878368932109427924420282403865 = (335525884191503748759861177564764971532252461630480397757516782410877180669840271402364653519748284264176586570252029425708 : Int) * 334035409813554047295303984255501004286641637226495728664831571928909287004328647618089472496878368932109427924420282403865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082P03LogY ^ 2) * q11EdgeS000G002082P03LogH1)) = q11EdgeS000G002082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P03LogY ^ 2) 0 5 q11EdgeS000G002082P03LogH1 q11EdgeS000G002082P03LogH0 q11EdgeS000G002082P03LogH1_exact hBridge32
theorem q11EdgeS000G002082P03LogP0_exact : (q11EdgeS000G002082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G002082P03LogP0 := by
  have hBridge1 : q11EdgeS000G002082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G002082P03LogP1_exact : (q11EdgeS000G002082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G002082P03LogP1 := by
  have hBridge1 : q11EdgeS000G002082P03LogP1 = N3.frac (12907441467946411402041) (972000202775513526084409) := rfl
  have hBridge2 : q11EdgeS000G002082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082P03LogY = N3.frac (-113610921429) (985900706347) := rfl
  have hInt4 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113610921429 : Int) * (-113610921429 : Int) * (972000202775513526084409 : Int) = (12907441467946411402041 : Int) * 985900706347 * 985900706347 := rfl
  have hBridge8 : (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) = N3.frac (12907441467946411402041) (972000202775513526084409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P03LogY ^ 2) = (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) := pow_two q11EdgeS000G002082P03LogY
  have hBridge10 : (q11EdgeS000G002082P03LogY ^ 2) = N3.frac (12907441467946411402041) (972000202775513526084409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12907441467946411402041 : Int) * (972000202775513526084409 : Int) = (12907441467946411402041 : Int) * 1 * 972000202775513526084409 := rfl
  have hBridge15 : (q11EdgeS000G002082P03LogP0 * (q11EdgeS000G002082P03LogY ^ 2)) = N3.frac (12907441467946411402041) (972000202775513526084409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12907441467946411402041 : Int) * 972000202775513526084409 = (12907441467946411402041 : Int) * 972000202775513526084409 := rfl
  have hBridge19 : (q11EdgeS000G002082P03LogP0 * (q11EdgeS000G002082P03LogY ^ 2)) = q11EdgeS000G002082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P03LogY ^ 2) 0 q11EdgeS000G002082P03LogP0 q11EdgeS000G002082P03LogP1 q11EdgeS000G002082P03LogP0_exact hBridge19
theorem q11EdgeS000G002082P03LogP2_exact : (q11EdgeS000G002082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G002082P03LogP2 := by
  have hBridge1 : q11EdgeS000G002082P03LogP2 = N3.frac (166602045248462611640986918210207211338965681) (944784394195639412616976863241109318439392879281) := rfl
  have hBridge2 : q11EdgeS000G002082P03LogP1 = N3.frac (12907441467946411402041) (972000202775513526084409) := rfl
  have hBridge3 : q11EdgeS000G002082P03LogY = N3.frac (-113610921429) (985900706347) := rfl
  have hInt4 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113610921429 : Int) * (-113610921429 : Int) * (972000202775513526084409 : Int) = (12907441467946411402041 : Int) * 985900706347 * 985900706347 := rfl
  have hBridge8 : (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) = N3.frac (12907441467946411402041) (972000202775513526084409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P03LogY ^ 2) = (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) := pow_two q11EdgeS000G002082P03LogY
  have hBridge10 : (q11EdgeS000G002082P03LogY ^ 2) = N3.frac (12907441467946411402041) (972000202775513526084409) := hBridge9.trans hBridge8
  have hInt11 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (944784394195639412616976863241109318439392879281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12907441467946411402041 : Int) * (12907441467946411402041 : Int) * (944784394195639412616976863241109318439392879281 : Int) = (166602045248462611640986918210207211338965681 : Int) * 972000202775513526084409 * 972000202775513526084409 := rfl
  have hBridge15 : (q11EdgeS000G002082P03LogP1 * (q11EdgeS000G002082P03LogY ^ 2)) = N3.frac (166602045248462611640986918210207211338965681) (944784394195639412616976863241109318439392879281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (944784394195639412616976863241109318439392879281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (944784394195639412616976863241109318439392879281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166602045248462611640986918210207211338965681 : Int) * 944784394195639412616976863241109318439392879281 = (166602045248462611640986918210207211338965681 : Int) * 944784394195639412616976863241109318439392879281 := rfl
  have hBridge19 : (q11EdgeS000G002082P03LogP1 * (q11EdgeS000G002082P03LogY ^ 2)) = q11EdgeS000G002082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P03LogY ^ 2) 1 q11EdgeS000G002082P03LogP1 q11EdgeS000G002082P03LogP2 q11EdgeS000G002082P03LogP1_exact hBridge19
theorem q11EdgeS000G002082P03LogP3_exact : (q11EdgeS000G002082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G002082P03LogP3 := by
  have hBridge1 : q11EdgeS000G002082P03LogP3 = N3.frac (2150406147484690706720487087393880899303260225069733330049992354921) (918330622737302213515045420332504974079291079162202800332651368353229929) := rfl
  have hBridge2 : q11EdgeS000G002082P03LogP2 = N3.frac (166602045248462611640986918210207211338965681) (944784394195639412616976863241109318439392879281) := rfl
  have hBridge3 : q11EdgeS000G002082P03LogY = N3.frac (-113610921429) (985900706347) := rfl
  have hInt4 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113610921429 : Int) * (-113610921429 : Int) * (972000202775513526084409 : Int) = (12907441467946411402041 : Int) * 985900706347 * 985900706347 := rfl
  have hBridge8 : (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) = N3.frac (12907441467946411402041) (972000202775513526084409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P03LogY ^ 2) = (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) := pow_two q11EdgeS000G002082P03LogY
  have hBridge10 : (q11EdgeS000G002082P03LogY ^ 2) = N3.frac (12907441467946411402041) (972000202775513526084409) := hBridge9.trans hBridge8
  have hInt11 : (944784394195639412616976863241109318439392879281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (918330622737302213515045420332504974079291079162202800332651368353229929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166602045248462611640986918210207211338965681 : Int) * (12907441467946411402041 : Int) * (918330622737302213515045420332504974079291079162202800332651368353229929 : Int) = (2150406147484690706720487087393880899303260225069733330049992354921 : Int) * 944784394195639412616976863241109318439392879281 * 972000202775513526084409 := rfl
  have hBridge15 : (q11EdgeS000G002082P03LogP2 * (q11EdgeS000G002082P03LogY ^ 2)) = N3.frac (2150406147484690706720487087393880899303260225069733330049992354921) (918330622737302213515045420332504974079291079162202800332651368353229929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (918330622737302213515045420332504974079291079162202800332651368353229929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (918330622737302213515045420332504974079291079162202800332651368353229929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2150406147484690706720487087393880899303260225069733330049992354921 : Int) * 918330622737302213515045420332504974079291079162202800332651368353229929 = (2150406147484690706720487087393880899303260225069733330049992354921 : Int) * 918330622737302213515045420332504974079291079162202800332651368353229929 := rfl
  have hBridge19 : (q11EdgeS000G002082P03LogP2 * (q11EdgeS000G002082P03LogY ^ 2)) = q11EdgeS000G002082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P03LogY ^ 2) 2 q11EdgeS000G002082P03LogP2 q11EdgeS000G002082P03LogP3 q11EdgeS000G002082P03LogP2_exact hBridge19
theorem q11EdgeS000G002082P03LogP4_exact : (q11EdgeS000G002082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G002082P03LogP4 := by
  have hBridge1 : q11EdgeS000G002082P03LogP4 = N3.frac (27756241480970783472592122167596410607205031756070597400569784042826897970349114895793761) (892617551515621363821967659467660412483880186708075153426786697548966710114062583078847439076961) := rfl
  have hBridge2 : q11EdgeS000G002082P03LogP3 = N3.frac (2150406147484690706720487087393880899303260225069733330049992354921) (918330622737302213515045420332504974079291079162202800332651368353229929) := rfl
  have hBridge3 : q11EdgeS000G002082P03LogY = N3.frac (-113610921429) (985900706347) := rfl
  have hInt4 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113610921429 : Int) * (-113610921429 : Int) * (972000202775513526084409 : Int) = (12907441467946411402041 : Int) * 985900706347 * 985900706347 := rfl
  have hBridge8 : (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) = N3.frac (12907441467946411402041) (972000202775513526084409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P03LogY ^ 2) = (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) := pow_two q11EdgeS000G002082P03LogY
  have hBridge10 : (q11EdgeS000G002082P03LogY ^ 2) = N3.frac (12907441467946411402041) (972000202775513526084409) := hBridge9.trans hBridge8
  have hInt11 : (918330622737302213515045420332504974079291079162202800332651368353229929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (892617551515621363821967659467660412483880186708075153426786697548966710114062583078847439076961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2150406147484690706720487087393880899303260225069733330049992354921 : Int) * (12907441467946411402041 : Int) * (892617551515621363821967659467660412483880186708075153426786697548966710114062583078847439076961 : Int) = (27756241480970783472592122167596410607205031756070597400569784042826897970349114895793761 : Int) * 918330622737302213515045420332504974079291079162202800332651368353229929 * 972000202775513526084409 := rfl
  have hBridge15 : (q11EdgeS000G002082P03LogP3 * (q11EdgeS000G002082P03LogY ^ 2)) = N3.frac (27756241480970783472592122167596410607205031756070597400569784042826897970349114895793761) (892617551515621363821967659467660412483880186708075153426786697548966710114062583078847439076961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (892617551515621363821967659467660412483880186708075153426786697548966710114062583078847439076961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (892617551515621363821967659467660412483880186708075153426786697548966710114062583078847439076961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27756241480970783472592122167596410607205031756070597400569784042826897970349114895793761 : Int) * 892617551515621363821967659467660412483880186708075153426786697548966710114062583078847439076961 = (27756241480970783472592122167596410607205031756070597400569784042826897970349114895793761 : Int) * 892617551515621363821967659467660412483880186708075153426786697548966710114062583078847439076961 := rfl
  have hBridge19 : (q11EdgeS000G002082P03LogP3 * (q11EdgeS000G002082P03LogY ^ 2)) = q11EdgeS000G002082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P03LogY ^ 2) 3 q11EdgeS000G002082P03LogP3 q11EdgeS000G002082P03LogP4 q11EdgeS000G002082P03LogP3_exact hBridge19
theorem q11EdgeS000G002082P03LogP5_exact : (q11EdgeS000G002082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G002082P03LogP5 := by
  have hBridge1 : q11EdgeS000G002082P03LogP5 = N3.frac (358262062285816605425007937051617975028963350801161496108189542380468506173694695769900737686058957961590466201) (867624441074166356611179179884418192952315940848040853674887199815348797413840643163868759732151607615868643959533201049) := rfl
  have hBridge2 : q11EdgeS000G002082P03LogP4 = N3.frac (27756241480970783472592122167596410607205031756070597400569784042826897970349114895793761) (892617551515621363821967659467660412483880186708075153426786697548966710114062583078847439076961) := rfl
  have hBridge3 : q11EdgeS000G002082P03LogY = N3.frac (-113610921429) (985900706347) := rfl
  have hInt4 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113610921429 : Int) * (-113610921429 : Int) * (972000202775513526084409 : Int) = (12907441467946411402041 : Int) * 985900706347 * 985900706347 := rfl
  have hBridge8 : (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) = N3.frac (12907441467946411402041) (972000202775513526084409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P03LogY ^ 2) = (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) := pow_two q11EdgeS000G002082P03LogY
  have hBridge10 : (q11EdgeS000G002082P03LogY ^ 2) = N3.frac (12907441467946411402041) (972000202775513526084409) := hBridge9.trans hBridge8
  have hInt11 : (892617551515621363821967659467660412483880186708075153426786697548966710114062583078847439076961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (867624441074166356611179179884418192952315940848040853674887199815348797413840643163868759732151607615868643959533201049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27756241480970783472592122167596410607205031756070597400569784042826897970349114895793761 : Int) * (12907441467946411402041 : Int) * (867624441074166356611179179884418192952315940848040853674887199815348797413840643163868759732151607615868643959533201049 : Int) = (358262062285816605425007937051617975028963350801161496108189542380468506173694695769900737686058957961590466201 : Int) * 892617551515621363821967659467660412483880186708075153426786697548966710114062583078847439076961 * 972000202775513526084409 := rfl
  have hBridge15 : (q11EdgeS000G002082P03LogP4 * (q11EdgeS000G002082P03LogY ^ 2)) = N3.frac (358262062285816605425007937051617975028963350801161496108189542380468506173694695769900737686058957961590466201) (867624441074166356611179179884418192952315940848040853674887199815348797413840643163868759732151607615868643959533201049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (867624441074166356611179179884418192952315940848040853674887199815348797413840643163868759732151607615868643959533201049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (867624441074166356611179179884418192952315940848040853674887199815348797413840643163868759732151607615868643959533201049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (358262062285816605425007937051617975028963350801161496108189542380468506173694695769900737686058957961590466201 : Int) * 867624441074166356611179179884418192952315940848040853674887199815348797413840643163868759732151607615868643959533201049 = (358262062285816605425007937051617975028963350801161496108189542380468506173694695769900737686058957961590466201 : Int) * 867624441074166356611179179884418192952315940848040853674887199815348797413840643163868759732151607615868643959533201049 := rfl
  have hBridge19 : (q11EdgeS000G002082P03LogP4 * (q11EdgeS000G002082P03LogY ^ 2)) = q11EdgeS000G002082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P03LogY ^ 2) 4 q11EdgeS000G002082P03LogP4 q11EdgeS000G002082P03LogP5 q11EdgeS000G002082P03LogP4_exact hBridge19
theorem q11EdgeS000G002082P03LogP6_exact : (q11EdgeS000G002082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G002082P03LogP6 := by
  have hBridge1 : q11EdgeS000G002082P03LogP6 = N3.frac (4624246599139949359485944368313060618719986919688858099045137389760429917300365808360657533379603730881105801218865669410547232916241) (843331132657081285222111488478587105007272519541978501478226429424237504185621431202571368584165361007195767263114281922478662325557126741345041) := rfl
  have hBridge2 : q11EdgeS000G002082P03LogP5 = N3.frac (358262062285816605425007937051617975028963350801161496108189542380468506173694695769900737686058957961590466201) (867624441074166356611179179884418192952315940848040853674887199815348797413840643163868759732151607615868643959533201049) := rfl
  have hBridge3 : q11EdgeS000G002082P03LogY = N3.frac (-113610921429) (985900706347) := rfl
  have hInt4 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113610921429 : Int) * (-113610921429 : Int) * (972000202775513526084409 : Int) = (12907441467946411402041 : Int) * 985900706347 * 985900706347 := rfl
  have hBridge8 : (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) = N3.frac (12907441467946411402041) (972000202775513526084409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P03LogY ^ 2) = (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) := pow_two q11EdgeS000G002082P03LogY
  have hBridge10 : (q11EdgeS000G002082P03LogY ^ 2) = N3.frac (12907441467946411402041) (972000202775513526084409) := hBridge9.trans hBridge8
  have hInt11 : (867624441074166356611179179884418192952315940848040853674887199815348797413840643163868759732151607615868643959533201049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (843331132657081285222111488478587105007272519541978501478226429424237504185621431202571368584165361007195767263114281922478662325557126741345041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (358262062285816605425007937051617975028963350801161496108189542380468506173694695769900737686058957961590466201 : Int) * (12907441467946411402041 : Int) * (843331132657081285222111488478587105007272519541978501478226429424237504185621431202571368584165361007195767263114281922478662325557126741345041 : Int) = (4624246599139949359485944368313060618719986919688858099045137389760429917300365808360657533379603730881105801218865669410547232916241 : Int) * 867624441074166356611179179884418192952315940848040853674887199815348797413840643163868759732151607615868643959533201049 * 972000202775513526084409 := rfl
  have hBridge15 : (q11EdgeS000G002082P03LogP5 * (q11EdgeS000G002082P03LogY ^ 2)) = N3.frac (4624246599139949359485944368313060618719986919688858099045137389760429917300365808360657533379603730881105801218865669410547232916241) (843331132657081285222111488478587105007272519541978501478226429424237504185621431202571368584165361007195767263114281922478662325557126741345041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (843331132657081285222111488478587105007272519541978501478226429424237504185621431202571368584165361007195767263114281922478662325557126741345041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (843331132657081285222111488478587105007272519541978501478226429424237504185621431202571368584165361007195767263114281922478662325557126741345041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4624246599139949359485944368313060618719986919688858099045137389760429917300365808360657533379603730881105801218865669410547232916241 : Int) * 843331132657081285222111488478587105007272519541978501478226429424237504185621431202571368584165361007195767263114281922478662325557126741345041 = (4624246599139949359485944368313060618719986919688858099045137389760429917300365808360657533379603730881105801218865669410547232916241 : Int) * 843331132657081285222111488478587105007272519541978501478226429424237504185621431202571368584165361007195767263114281922478662325557126741345041 := rfl
  have hBridge19 : (q11EdgeS000G002082P03LogP5 * (q11EdgeS000G002082P03LogY ^ 2)) = q11EdgeS000G002082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P03LogY ^ 2) 5 q11EdgeS000G002082P03LogP5 q11EdgeS000G002082P03LogP6 q11EdgeS000G002082P03LogP5_exact hBridge19
def q11EdgeS000G002082P03LogPositive : QI := ⟨((1269710163535 : Rat) / 1099511627776), ((1269710163541 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082P03LogPositive_exact : logPos q11EdgeS000G002082P03LogArgument q11EdgeS000G002082P03LogK = q11EdgeS000G002082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G002082P03LogArgument q11EdgeS000G002082P03LogK q11EdgeS000G002082P03LogDown q11EdgeS000G002082P03LogUp q11EdgeS000G002082P03LogY q11EdgeS000G002082P03LogH0 q11EdgeS000G002082P03LogP6 q11EdgeS000G002082P03LogPositive
    q11EdgeS000G002082P03LogDown_exact q11EdgeS000G002082P03LogUp_exact q11EdgeS000G002082P03LogY_exact q11EdgeS000G002082P03LogH0_exact q11EdgeS000G002082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P03LogDown = N3.frac (436144892459) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G002082P03LogUp = N3.frac (872289784919) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G002082P03LogY = N3.frac (-113610921429) (985900706347) := rfl
  have hBridge7 : q11EdgeS000G002082P03LogH0 = N3.frac (335525884191503748759861177564764971532252461630480397757516782410877180669840271402364653519748284264176586570252029425708) (334035409813554047295303984255501004286641637226495728664831571928909287004328647618089472496878368932109427924420282403865) := rfl
  have hBridge8 : q11EdgeS000G002082P03LogP6 = N3.frac (4624246599139949359485944368313060618719986919688858099045137389760429917300365808360657533379603730881105801218865669410547232916241) (843331132657081285222111488478587105007272519541978501478226429424237504185621431202571368584165361007195767263114281922478662325557126741345041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (436144892459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436144892458 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G002082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (985900706347 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985900706346 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-113610921429 : Int) * 1 < (0 : Int) * 985900706347 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113610921428 rfl
  have hBridge16 : q11EdgeS000G002082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G002082P03LogY) = N3.frac (113610921429) (985900706347) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-113610921429) (985900706347))
  have hInt18 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (334035409813554047295303984255501004286641637226495728664831571928909287004328647618089472496878368932109427924420282403865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (329325746480092550802900842973581807046567864998062668914235901982498003326855761333201670029317013682711945079384042552463718622831155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-113610921429 : Int) * (335525884191503748759861177564764971532252461630480397757516782410877180669840271402364653519748284264176586570252029425708 : Int) * (329325746480092550802900842973581807046567864998062668914235901982498003326855761333201670029317013682711945079384042552463718622831155 : Int) = (-38119404866276685589715544433257930739602156157692345701153906960631056568050260664274086295838930623394923256214319903811907580696732 : Int) * 985900706347 * 334035409813554047295303984255501004286641637226495728664831571928909287004328647618089472496878368932109427924420282403865 := rfl
  have hBridge22 : (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogH0) = N3.frac (-38119404866276685589715544433257930739602156157692345701153906960631056568050260664274086295838930623394923256214319903811907580696732) (329325746480092550802900842973581807046567864998062668914235901982498003326855761333201670029317013682711945079384042552463718622831155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (329325746480092550802900842973581807046567864998062668914235901982498003326855761333201670029317013682711945079384042552463718622831155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (329325746480092550802900842973581807046567864998062668914235901982498003326855761333201670029317013682711945079384042552463718622831155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38119404866276685589715544433257930739602156157692345701153906960631056568050260664274086295838930623394923256214319903811907580696732 : Int) * (329325746480092550802900842973581807046567864998062668914235901982498003326855761333201670029317013682711945079384042552463718622831155 : Int) = (-76238809732553371179431088866515861479204312315384691402307813921262113136100521328548172591677861246789846512428639807623815161393464 : Int) * 1 * 329325746480092550802900842973581807046567864998062668914235901982498003326855761333201670029317013682711945079384042552463718622831155 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogH0)) = N3.frac (-76238809732553371179431088866515861479204312315384691402307813921262113136100521328548172591677861246789846512428639807623815161393464) (329325746480092550802900842973581807046567864998062668914235901982498003326855761333201670029317013682711945079384042552463718622831155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (843331132657081285222111488478587105007272519541978501478226429424237504185621431202571368584165361007195767263114281922478662325557126741345041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (831440759371031998031874289273822579211235837588358965525272020410159499898492538023756177929807114736444558294412989546355406283802468924591878290745675227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113610921429 : Int) * (4624246599139949359485944368313060618719986919688858099045137389760429917300365808360657533379603730881105801218865669410547232916241 : Int) * (831440759371031998031874289273822579211235837588358965525272020410159499898492538023756177929807114736444558294412989546355406283802468924591878290745675227 : Int) = (525364917043209245655596501458280167227910560484678590617347403912582352467672827646620734319567104300288572122912639999907170422740418789028389 : Int) * 985900706347 * 843331132657081285222111488478587105007272519541978501478226429424237504185621431202571368584165361007195767263114281922478662325557126741345041 := rfl
  have hBridge32 : ((-q11EdgeS000G002082P03LogY) * q11EdgeS000G002082P03LogP6) = N3.frac (525364917043209245655596501458280167227910560484678590617347403912582352467672827646620734319567104300288572122912639999907170422740418789028389) (831440759371031998031874289273822579211235837588358965525272020410159499898492538023756177929807114736444558294412989546355406283802468924591878290745675227) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (985900706347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-113610921429 : Int) * (-113610921429 : Int) * (972000202775513526084409 : Int) = (12907441467946411402041 : Int) * 985900706347 * 985900706347 := rfl
  have hBridge37 : (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) = N3.frac (12907441467946411402041) (972000202775513526084409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G002082P03LogY ^ 2) = (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogY) := pow_two q11EdgeS000G002082P03LogY
  have hBridge39 : (q11EdgeS000G002082P03LogY ^ 2) = N3.frac (12907441467946411402041) (972000202775513526084409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 972000202775513526084409 - (12907441467946411402041 : Int) * 1) * (972000202775513526084409 : Int) = (959092761307567114682368 : Int) * 1 * 972000202775513526084409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G002082P03LogY ^ 2)) = N3.frac (959092761307567114682368) (972000202775513526084409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (831440759371031998031874289273822579211235837588358965525272020410159499898492538023756177929807114736444558294412989546355406283802468924591878290745675227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (972000202775513526084409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (820399843016279910962561069023985491396071704595537654891770272752744054122998418035880658233491292928671334643953304376678832861667116781144806758079791104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (959092761307567114682368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (525364917043209245655596501458280167227910560484678590617347403912582352467672827646620734319567104300288572122912639999907170422740418789028389 : Int) * 972000202775513526084409 * (820399843016279910962561069023985491396071704595537654891770272752744054122998418035880658233491292928671334643953304376678832861667116781144806758079791104 : Int) = (525364917043209245655596501458280167227910560484678590617347403912582352467672827646620734319567104300288572122912639999907170422740418789028389 : Int) * 831440759371031998031874289273822579211235837588358965525272020410159499898492538023756177929807114736444558294412989546355406283802468924591878290745675227 * (959092761307567114682368 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G002082P03LogY) * q11EdgeS000G002082P03LogP6) / ((1 : Rat) - (q11EdgeS000G002082P03LogY ^ 2))) = N3.frac (525364917043209245655596501458280167227910560484678590617347403912582352467672827646620734319567104300288572122912639999907170422740418789028389) (820399843016279910962561069023985491396071704595537654891770272752744054122998418035880658233491292928671334643953304376678832861667116781144806758079791104) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (820399843016279910962561069023985491396071704595537654891770272752744054122998418035880658233491292928671334643953304376678832861667116781144806758079791104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (410199921508139955481280534511992745698035852297768827445885136376372027061499209017940329116745646464335667321976652188339416430833558390572403379039895552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (525364917043209245655596501458280167227910560484678590617347403912582352467672827646620734319567104300288572122912639999907170422740418789028389 : Int) * (410199921508139955481280534511992745698035852297768827445885136376372027061499209017940329116745646464335667321976652188339416430833558390572403379039895552 : Int) = (525364917043209245655596501458280167227910560484678590617347403912582352467672827646620734319567104300288572122912639999907170422740418789028389 : Int) * 1 * 820399843016279910962561069023985491396071704595537654891770272752744054122998418035880658233491292928671334643953304376678832861667116781144806758079791104 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G002082P03LogY) * q11EdgeS000G002082P03LogP6) / ((1 : Rat) - (q11EdgeS000G002082P03LogY ^ 2)))) = N3.frac (525364917043209245655596501458280167227910560484678590617347403912582352467672827646620734319567104300288572122912639999907170422740418789028389) (410199921508139955481280534511992745698035852297768827445885136376372027061499209017940329116745646464335667321976652188339416430833558390572403379039895552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G002082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G002082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G002082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G002082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((872289784919 : Int) * 549755813888 - (436144892459 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G002082P03LogUp - q11EdgeS000G002082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872289784918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (436144892459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (872289784918 : Int) = (1 : Int) * 1099511627776 * (436144892459 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G002082P03LogUp - q11EdgeS000G002082P03LogDown) / q11EdgeS000G002082P03LogDown) = N3.frac (1) (872289784918) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (329325746480092550802900842973581807046567864998062668914235901982498003326855761333201670029317013682711945079384042552463718622831155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (410199921508139955481280534511992745698035852297768827445885136376372027061499209017940329116745646464335667321976652188339416430833558390572403379039895552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (157926969780633882860293005787117207093743803134640998566665777504903230418677195471907026709947073888769231918961011092510675325870919980370375300930359787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76238809732553371179431088866515861479204312315384691402307813921262113136100521328548172591677861246789846512428639807623815161393464 : Int) * 410199921508139955481280534511992745698035852297768827445885136376372027061499209017940329116745646464335667321976652188339416430833558390572403379039895552 - (525364917043209245655596501458280167227910560484678590617347403912582352467672827646620734319567104300288572122912639999907170422740418789028389 : Int) * 329325746480092550802900842973581807046567864998062668914235901982498003326855761333201670029317013682711945079384042552463718622831155) * (157926969780633882860293005787117207093743803134640998566665777504903230418677195471907026709947073888769231918961011092510675325870919980370375300930359787520 : Int) = (-36560045272800683033360568446794621146012165854241717153392390530402861281815647965286237612558195661549831292544130424341606163431862315723746783730091551141 : Int) * 329325746480092550802900842973581807046567864998062668914235901982498003326855761333201670029317013682711945079384042552463718622831155 * 410199921508139955481280534511992745698035852297768827445885136376372027061499209017940329116745646464335667321976652188339416430833558390572403379039895552 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P03LogY) * q11EdgeS000G002082P03LogP6) / ((1 : Rat) - (q11EdgeS000G002082P03LogY ^ 2))))) = N3.frac (-36560045272800683033360568446794621146012165854241717153392390530402861281815647965286237612558195661549831292544130424341606163431862315723746783730091551141) (157926969780633882860293005787117207093743803134640998566665777504903230418677195471907026709947073888769231918961011092510675325870919980370375300930359787520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G002082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (157926969780633882860293005787117207093743803134640998566665777504903230418677195471907026709947073888769231918961011092510675325870919980370375300930359787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (15061089494765651975659657076560707768797283471550083023706987143030474702708930537405684157366473568798945609947301015139644177043048856770551233380352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-36560045272800683033360568446794621146012165854241717153392390530402861281815647965286237612558195661549831292544130424341606163431862315723746783730091551141 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 157926969780633882860293005787117207093743803134640998566665777504903230418677195471907026709947073888769231918961011092510675325870919980370375300930359787520) * (15061089494765651975659657076560707768797283471550083023706987143030474702708930537405684157366473568798945609947301015139644177043048856770551233380352000000000000000000000 : Int) = (17392465820583671371362380001882088081788396075569524967827819608393707653750688739861880236485322148634893213169555123276471455700328326655946196923717851958132170256046443 : Int) * 157926969780633882860293005787117207093743803134640998566665777504903230418677195471907026709947073888769231918961011092510675325870919980370375300930359787520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P03LogY) * q11EdgeS000G002082P03LogP6) / ((1 : Rat) - (q11EdgeS000G002082P03LogY ^ 2))))) + ((q11EdgeS000G002082P03LogK : Rat) * L2.lo)) = N3.frac (17392465820583671371362380001882088081788396075569524967827819608393707653750688739861880236485322148634893213169555123276471455700328326655946196923717851958132170256046443) (15061089494765651975659657076560707768797283471550083023706987143030474702708930537405684157366473568798945609947301015139644177043048856770551233380352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (329325746480092550802900842973581807046567864998062668914235901982498003326855761333201670029317013682711945079384042552463718622831155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (410199921508139955481280534511992745698035852297768827445885136376372027061499209017940329116745646464335667321976652188339416430833558390572403379039895552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (157926969780633882860293005787117207093743803134640998566665777504903230418677195471907026709947073888769231918961011092510675325870919980370375300930359787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76238809732553371179431088866515861479204312315384691402307813921262113136100521328548172591677861246789846512428639807623815161393464 : Int) * 410199921508139955481280534511992745698035852297768827445885136376372027061499209017940329116745646464335667321976652188339416430833558390572403379039895552 + (525364917043209245655596501458280167227910560484678590617347403912582352467672827646620734319567104300288572122912639999907170422740418789028389 : Int) * 329325746480092550802900842973581807046567864998062668914235901982498003326855761333201670029317013682711945079384042552463718622831155) * (157926969780633882860293005787117207093743803134640998566665777504903230418677195471907026709947073888769231918961011092510675325870919980370375300930359787520 : Int) = (-36560045272396152047237297327639811839889290125476226021819188015627503780802959553886129535270297696123764622232908223806963430631933794498236661262539691611 : Int) * 329325746480092550802900842973581807046567864998062668914235901982498003326855761333201670029317013682711945079384042552463718622831155 * 410199921508139955481280534511992745698035852297768827445885136376372027061499209017940329116745646464335667321976652188339416430833558390572403379039895552 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P03LogY) * q11EdgeS000G002082P03LogP6) / ((1 : Rat) - (q11EdgeS000G002082P03LogY ^ 2))))) = N3.frac (-36560045272396152047237297327639811839889290125476226021819188015627503780802959553886129535270297696123764622232908223806963430631933794498236661262539691611) (157926969780633882860293005787117207093743803134640998566665777504903230418677195471907026709947073888769231918961011092510675325870919980370375300930359787520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (157926969780633882860293005787117207093743803134640998566665777504903230418677195471907026709947073888769231918961011092510675325870919980370375300930359787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872289784918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (157926969780633882860293005787117207093743803134640998566665777504903230418677195471907026709947073888769231918961011092510675325870919980370375300930359787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-36560045272396152047237297327639811839889290125476226021819188015627503780802959553886129535270297696123764622232908223806963430631933794498236661262539691611 : Int) * 872289784918 + (1 : Int) * 157926969780633882860293005787117207093743803134640998566665777504903230418677195471907026709947073888769231918961011092510675325870919980370375300930359787520) * (157926969780633882860293005787117207093743803134640998566665777504903230418677195471907026709947073888769231918961011092510675325870919980370375300930359787520 : Int) = (-36560045272215103303446860896183597099088987373060790331680151565535328545238941571335839014510581532059956630555003286244787099548784477927151097146711610971 : Int) * 157926969780633882860293005787117207093743803134640998566665777504903230418677195471907026709947073888769231918961011092510675325870919980370375300930359787520 * 872289784918 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P03LogY) * q11EdgeS000G002082P03LogP6) / ((1 : Rat) - (q11EdgeS000G002082P03LogY ^ 2))))) + ((q11EdgeS000G002082P03LogUp - q11EdgeS000G002082P03LogDown) / q11EdgeS000G002082P03LogDown)) = N3.frac (-36560045272215103303446860896183597099088987373060790331680151565535328545238941571335839014510581532059956630555003286244787099548784477927151097146711610971) (157926969780633882860293005787117207093743803134640998566665777504903230418677195471907026709947073888769231918961011092510675325870919980370375300930359787520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G002082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (157926969780633882860293005787117207093743803134640998566665777504903230418677195471907026709947073888769231918961011092510675325870919980370375300930359787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (15061089494765651975659657076560707768797283471550083023706987143030474702708930537405684157366473568798945609947301015139644177043048856770551233380352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-36560045272215103303446860896183597099088987373060790331680151565535328545238941571335839014510581532059956630555003286244787099548784477927151097146711610971 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 157926969780633882860293005787117207093743803134640998566665777504903230418677195471907026709947073888769231918961011092510675325870919980370375300930359787520) * (15061089494765651975659657076560707768797283471550083023706987143030474702708930537405684157366473568798945609947301015139644177043048856770551233380352000000000000000000000 : Int) = (17392465820639516606255183336134664128984189655887514435057636671833726759062086096749717175237016686792708070214635430843529783157851659250018256291386173580097650164213397 : Int) * 157926969780633882860293005787117207093743803134640998566665777504903230418677195471907026709947073888769231918961011092510675325870919980370375300930359787520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P03LogY) * q11EdgeS000G002082P03LogP6) / ((1 : Rat) - (q11EdgeS000G002082P03LogY ^ 2))))) + ((q11EdgeS000G002082P03LogUp - q11EdgeS000G002082P03LogDown) / q11EdgeS000G002082P03LogDown)) + ((q11EdgeS000G002082P03LogK : Rat) * L2.hi)) = N3.frac (17392465820639516606255183336134664128984189655887514435057636671833726759062086096749717175237016686792708070214635430843529783157851659250018256291386173580097650164213397) (15061089494765651975659657076560707768797283471550083023706987143030474702708930537405684157366473568798945609947301015139644177043048856770551233380352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (15061089494765651975659657076560707768797283471550083023706987143030474702708930537405684157366473568798945609947301015139644177043048856770551233380352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269710163535 : Int) * 15061089494765651975659657076560707768797283471550083023706987143030474702708930537405684157366473568798945609947301015139644177043048856770551233380352000000000000000000000 ≤ (17392465820583671371362380001882088081788396075569524967827819608393707653750688739861880236485322148634893213169555123276471455700328326655946196923717851958132170256046443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14229579417181600456928333950025023312050267661614041222489904786052867892323490141596550811332949182234619214644357843628215833990255181610970332371771518777195249184800768 rfl
  have hInt115 : (17392465820583671371362380001882088081788396075569524967827819608393707653750688739861880236485322148634893213169555123276471455700328326655946196923717851958132170256046443 : Int) * 1099511627776 < ((1269710163535 : Int)+1) * 15061089494765651975659657076560707768797283471550083023706987143030474702708930537405684157366473568798945609947301015139644177043048856770551233380352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 831510077584051518731323126535684456747015809936041801217082356977606810385440395809133346033524386564326395302943171511428343052793675159580901008580481222804750815199231 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P03LogY) * q11EdgeS000G002082P03LogP6) / ((1 : Rat) - (q11EdgeS000G002082P03LogY ^ 2))))) + ((q11EdgeS000G002082P03LogK : Rat) * L2.lo))) = N3.frac (1269710163535) 1099511627776 := root129_rdn_cert (1269710163535 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (15061089494765651975659657076560707768797283471550083023706987143030474702708930537405684157366473568798945609947301015139644177043048856770551233380352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269710163541 : Int)-1) * 15061089494765651975659657076560707768797283471550083023706987143030474702708930537405684157366473568798945609947301015139644177043048856770551233380352000000000000000000000 < (17392465820639516606255183336134664128984189655887514435057636671833726759062086096749717175237016686792708070214635430843529783157851659250018256291386173580097650164213397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326617063872607490520154540696284143587445113342795009590633692374169615668435437104605152728139183112881550606884666687509866783417541343719737707172849086865838096515071 rfl
  have hInt119 : (17392465820639516606255183336134664128984189655887514435057636671833726759062086096749717175237016686792708070214635430843529783157851659250018256291386173580097650164213397 : Int) * 1099511627776 ≤ (1269710163541 : Int) * 15061089494765651975659657076560707768797283471550083023706987143030474702708930537405684157366473568798945609947301015139644177043048856770551233380352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14734472430893044485139502535864423625209838358207288014116353450656305087040495100301079004638334385686064059340416348452134310259631315426831495673179150913134161903484928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P03LogY) * q11EdgeS000G002082P03LogP6) / ((1 : Rat) - (q11EdgeS000G002082P03LogY ^ 2))))) + ((q11EdgeS000G002082P03LogUp - q11EdgeS000G002082P03LogDown) / q11EdgeS000G002082P03LogDown)) + ((q11EdgeS000G002082P03LogK : Rat) * L2.hi))) = N3.frac (1269710163541) 1099511627776 := root129_rup_cert (1269710163541 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G002082P03LogPositive.lo = N3.frac (1269710163535) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G002082P03LogPositive.hi = N3.frac (1269710163541) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269710163535 : Int) * 1099511627776 = (1269710163535 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P03LogY) * q11EdgeS000G002082P03LogP6) / ((1 : Rat) - (q11EdgeS000G002082P03LogY ^ 2))))) + ((q11EdgeS000G002082P03LogK : Rat) * L2.lo))) = q11EdgeS000G002082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269710163541 : Int) * 1099511627776 = (1269710163541 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G002082P03LogY * q11EdgeS000G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P03LogY) * q11EdgeS000G002082P03LogP6) / ((1 : Rat) - (q11EdgeS000G002082P03LogY ^ 2))))) + ((q11EdgeS000G002082P03LogUp - q11EdgeS000G002082P03LogDown) / q11EdgeS000G002082P03LogDown)) + ((q11EdgeS000G002082P03LogK : Rat) * L2.hi))) = q11EdgeS000G002082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G002082P03LogValue : QI := ⟨((1269710163535 : Rat) / 1099511627776), ((1269710163541 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082P03LogValue_exact : logI q11EdgeS000G002082P03LogArgument = q11EdgeS000G002082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G002082P03LogArgument q11EdgeS000G002082P03LogK q11EdgeS000G002082P03LogPositive q11EdgeS000G002082P03LogValue q11EdgeS000G002082P03LogK_exact q11EdgeS000G002082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P03LogArgument = N3.frac (309901863909306384510583057034115231468001) (97656968111062426932268535271491626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97656968111062426932268535271491626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97656968111062426932268535271491626562499 rfl
  have hInt7 : (0 : Int) * 97656968111062426932268535271491626562500 < (309901863909306384510583057034115231468001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309901863909306384510583057034115231468000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G002082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082P03LogPositive.lo = N3.frac (1269710163535) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G002082P03LogPositive.hi = N3.frac (1269710163541) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G002082P03LogValue.lo = N3.frac (1269710163535) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G002082P03LogValue.hi = N3.frac (1269710163541) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269710163535 : Int) * 1099511627776 = (1269710163535 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G002082P03LogPositive.lo = q11EdgeS000G002082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1269710163541 : Int) * 1099511627776 = (1269710163541 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G002082P03LogPositive.hi = q11EdgeS000G002082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G002082P03AtanMagnitude : Rat := ((556686609314124452751 : Rat) / 1372195193750000000)
def q11EdgeS000G002082P03AtanReduced : Rat := ((1372195193750000000 : Rat) / 556686609314124452751)
def q11EdgeS000G002082P03AtanRatio : Rat := ((1372195193750000000 : Rat) / 556686609314124452751)
def q11EdgeS000G002082P03AtanDown : Rat := ((1355111247 : Rat) / 549755813888)
def q11EdgeS000G002082P03AtanUp : Rat := ((2710222495 : Rat) / 1099511627776)
def q11EdgeS000G002082P03AtanIndex : Nat := 0
theorem q11EdgeS000G002082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G002082P03AtanArgument = q11EdgeS000G002082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G002082P03AtanArgument = N3.frac (556686609314124452751) (1372195193750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1372195193750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1372195193749999999 rfl
  have hInt5 : (0 : Int) * 1372195193750000000 ≤ (556686609314124452751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556686609314124452751 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G002082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G002082P03AtanMagnitude = N3.frac (556686609314124452751) (1372195193750000000) := rfl
  have hInt8 : (1372195193750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1372195193750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556686609314124452751 : Int) * 1372195193750000000 = (556686609314124452751 : Int) * 1372195193750000000 := rfl
  have hBridge11 : q11EdgeS000G002082P03AtanArgument = q11EdgeS000G002082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G002082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G002082P03AtanMagnitude = q11EdgeS000G002082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G002082P03AtanMagnitude = N3.frac (556686609314124452751) (1372195193750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1372195193750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1372195193749999999 rfl
  have hInt5 : (1 : Int) * 1372195193750000000 < (556686609314124452751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 555314414120374452750 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G002082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1372195193750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (556686609314124452751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556686609314124452751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1372195193750000000 * (556686609314124452751 : Int) = (1372195193750000000 : Int) * 1 * (556686609314124452751 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G002082P03AtanMagnitude) = N3.frac (1372195193750000000) (556686609314124452751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G002082P03AtanReduced = N3.frac (1372195193750000000) (556686609314124452751) := rfl
  have hInt14 : (556686609314124452751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (556686609314124452751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1372195193750000000 : Int) * 556686609314124452751 = (1372195193750000000 : Int) * 556686609314124452751 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G002082P03AtanMagnitude) = q11EdgeS000G002082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G002082P03AtanIndex_exact : atIdx q11EdgeS000G002082P03AtanReduced = q11EdgeS000G002082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G002082P03AtanReduced = N3.frac (1372195193750000000) (556686609314124452751) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (556686609314124452751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556686609314124452750 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1372195193750000000 : Int) * 8 < (1 : Int) * 556686609314124452751 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545709047764124452750 rfl
  have hBridge13 : q11EdgeS000G002082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G002082P03AtanIndex]
theorem q11EdgeS000G002082P03AtanRatio_exact : (q11EdgeS000G002082P03AtanReduced - (q11EdgeS000G002082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G002082P03AtanReduced * ((q11EdgeS000G002082P03AtanIndex : Rat) / 4)) = q11EdgeS000G002082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G002082P03AtanReduced = N3.frac (1372195193750000000) (556686609314124452751) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G002082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G002082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G002082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G002082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (556686609314124452751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (556686609314124452751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1372195193750000000 : Int) * 1 - (0 : Int) * 556686609314124452751) * (556686609314124452751 : Int) = (1372195193750000000 : Int) * 556686609314124452751 * 1 := rfl
  have hBridge16 : (q11EdgeS000G002082P03AtanReduced - ((q11EdgeS000G002082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1372195193750000000) (556686609314124452751) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (556686609314124452751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1372195193750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 556686609314124452751 * 1 := rfl
  have hBridge22 : (q11EdgeS000G002082P03AtanReduced * ((q11EdgeS000G002082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G002082P03AtanReduced * ((q11EdgeS000G002082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (556686609314124452751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (556686609314124452751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1372195193750000000 : Int) * 1 * (556686609314124452751 : Int) = (1372195193750000000 : Int) * 556686609314124452751 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082P03AtanReduced - ((q11EdgeS000G002082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082P03AtanReduced * ((q11EdgeS000G002082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1372195193750000000) (556686609314124452751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G002082P03AtanRatio = N3.frac (1372195193750000000) (556686609314124452751) := rfl
  have hInt35 : (556686609314124452751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (556686609314124452751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1372195193750000000 : Int) * 556686609314124452751 = (1372195193750000000 : Int) * 556686609314124452751 := rfl
  have hBridge38 : ((q11EdgeS000G002082P03AtanReduced - ((q11EdgeS000G002082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082P03AtanReduced * ((q11EdgeS000G002082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G002082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G002082P03AtanDown_exact : rdn q11EdgeS000G002082P03AtanRatio = q11EdgeS000G002082P03AtanDown := by
  have hBridge1 : q11EdgeS000G002082P03AtanRatio = N3.frac (1372195193750000000) (556686609314124452751) := rfl
  have hInt2 : 0 < (556686609314124452751 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2710222494 : Int) * 556686609314124452751 ≤ (1372195193750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 434736197838799619006 rfl
  have hInt4 : (1372195193750000000 : Int) * 1099511627776 < ((2710222494 : Int)+1) * 556686609314124452751 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121950411475324833744 rfl
  have hBridge5 : (rdn q11EdgeS000G002082P03AtanRatio) = N3.frac (2710222494) 1099511627776 := root129_rdn_cert (2710222494 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082P03AtanDown = N3.frac (1355111247) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2710222494 : Int) * 549755813888 = (1355111247 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G002082P03AtanRatio) = q11EdgeS000G002082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G002082P03AtanUp_exact : rup q11EdgeS000G002082P03AtanRatio = q11EdgeS000G002082P03AtanUp := by
  have hBridge1 : q11EdgeS000G002082P03AtanRatio = N3.frac (1372195193750000000) (556686609314124452751) := rfl
  have hInt2 : 0 < (556686609314124452751 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2710222495 : Int)-1) * 556686609314124452751 < (1372195193750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434736197838799619005 rfl
  have hInt4 : (1372195193750000000 : Int) * 1099511627776 ≤ (2710222495 : Int) * 556686609314124452751 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121950411475324833745 rfl
  have hBridge5 : (rup q11EdgeS000G002082P03AtanRatio) = N3.frac (2710222495) 1099511627776 := root129_rup_cert (2710222495 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082P03AtanUp = N3.frac (2710222495) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2710222495 : Int) * 1099511627776 = (2710222495 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G002082P03AtanRatio) = q11EdgeS000G002082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G002082P03AtanH0 : Rat := ((138694780913469432231789766970218304317326447005755361268389832870489337184752317849271313678565430216457385103885958299 : Rat) / (55 * 2 ^ 390))
def q11EdgeS000G002082P03AtanH1 : Rat := ((458901791806418884381808943595472163390063323636890021418870535453226287295764814008286725093007 : Rat) / (165 * 2 ^ 312))
def q11EdgeS000G002082P03AtanH2 : Rat := ((303675521330373738960869959400915408789464166470557527619376430527479899 : Rat) / (55 * 2 ^ 234))
def q11EdgeS000G002082P03AtanH3 : Rat := ((1004777627392678149623717794663062129410821659975 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G002082P03AtanH4 : Rat := ((3324529477001804517386903 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G002082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082P03AtanP1 : Rat := ((1836326491745895009 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G002082P03AtanP2 : Rat := ((3372094984287786610619126202451110081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G002082P03AtanP3 : Rat := ((6192267352331120139489196809351035208446862346927485729 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G002082P03AtanP4 : Rat := ((11371024583058847828345054336748358181058341984457163766470385029179826561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G002082P03AtanP5 : Rat := ((20880913680164782562847744515858509688248413458791935703116659623758625256323279446335534049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G002082P03AtanP6 : Rat := ((38344174962745860762806919265269312409596696749743205939883165340941678706041479706694633878345150245498661441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G002082P03AtanH6_exact : hsum (-q11EdgeS000G002082P03AtanDown ^ 2) 6 0 = q11EdgeS000G002082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G002082P03AtanDown = N3.frac (1355111247) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1355111247 : Int) * (1355111247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1836326491745895009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P03AtanDown ^ 2) = (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) := pow_two q11EdgeS000G002082P03AtanDown
  have hBridge8 : (q11EdgeS000G002082P03AtanDown ^ 2) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P03AtanDown ^ 2)) = N3.frac (-1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G002082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G002082P03AtanH5_exact : hsum (-q11EdgeS000G002082P03AtanDown ^ 2) 5 1 = q11EdgeS000G002082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G002082P03AtanDown = N3.frac (1355111247) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1355111247 : Int) * (1355111247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1836326491745895009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P03AtanDown ^ 2) = (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) := pow_two q11EdgeS000G002082P03AtanDown
  have hBridge8 : (q11EdgeS000G002082P03AtanDown ^ 2) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P03AtanDown ^ 2)) = N3.frac (-1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1836326491745895009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P03AtanDown ^ 2)) * q11EdgeS000G002082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082P03AtanDown ^ 2)) * q11EdgeS000G002082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082P03AtanDown ^ 2)) * q11EdgeS000G002082P03AtanH6)) = q11EdgeS000G002082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P03AtanDown ^ 2) 5 0 q11EdgeS000G002082P03AtanH6 q11EdgeS000G002082P03AtanH5 q11EdgeS000G002082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_546098b1c640ddd0 : q11EdgeS000G002082P03AtanH4 = N3.frac (3324529477001804517386903) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G002082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P03AtanH4_exact : hsum (-q11EdgeS000G002082P03AtanDown ^ 2) 4 2 = q11EdgeS000G002082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G002082P03AtanDown = N3.frac (1355111247) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1355111247 : Int) * (1355111247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1836326491745895009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P03AtanDown ^ 2) = (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) := pow_two q11EdgeS000G002082P03AtanDown
  have hBridge8 : (q11EdgeS000G002082P03AtanDown ^ 2) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P03AtanDown ^ 2)) = N3.frac (-1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P03AtanH4 = N3.frac (3324529477001804517386903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_546098b1c640ddd0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1836326491745895009 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1836326491745895009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P03AtanDown ^ 2)) * q11EdgeS000G002082P03AtanH5) = N3.frac (-1836326491745895009) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1836326491745895009 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324529477001804517386903 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082P03AtanDown ^ 2)) * q11EdgeS000G002082P03AtanH5)) = N3.frac (3324529477001804517386903) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324529477001804517386903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324529477001804517386903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082P03AtanDown ^ 2)) * q11EdgeS000G002082P03AtanH5)) = q11EdgeS000G002082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P03AtanDown ^ 2) 4 1 q11EdgeS000G002082P03AtanH5 q11EdgeS000G002082P03AtanH4 q11EdgeS000G002082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ffbafeac06d049e0 : q11EdgeS000G002082P03AtanH3 = N3.frac (1004777627392678149623717794663062129410821659975) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G002082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P03AtanH3_exact : hsum (-q11EdgeS000G002082P03AtanDown ^ 2) 3 3 = q11EdgeS000G002082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G002082P03AtanDown = N3.frac (1355111247) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1355111247 : Int) * (1355111247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1836326491745895009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P03AtanDown ^ 2) = (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) := pow_two q11EdgeS000G002082P03AtanDown
  have hBridge8 : (q11EdgeS000G002082P03AtanDown ^ 2) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P03AtanDown ^ 2)) = N3.frac (-1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P03AtanH3 = N3.frac (1004777627392678149623717794663062129410821659975) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ffbafeac06d049e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P03AtanH4 = N3.frac (3324529477001804517386903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_546098b1c640ddd0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1836326491745895009 : Int) * (3324529477001804517386903 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-678324616800948759361118483206657518851903 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P03AtanDown ^ 2)) * q11EdgeS000G002082P03AtanH4) = N3.frac (-678324616800948759361118483206657518851903) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-678324616800948759361118483206657518851903 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004777627392678149623717794663062129410821659975 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082P03AtanDown ^ 2)) * q11EdgeS000G002082P03AtanH4)) = N3.frac (1004777627392678149623717794663062129410821659975) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004777627392678149623717794663062129410821659975 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004777627392678149623717794663062129410821659975 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082P03AtanDown ^ 2)) * q11EdgeS000G002082P03AtanH4)) = q11EdgeS000G002082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P03AtanDown ^ 2) 3 2 q11EdgeS000G002082P03AtanH4 q11EdgeS000G002082P03AtanH3 q11EdgeS000G002082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3878e49ca642856c : q11EdgeS000G002082P03AtanH2 = N3.frac (303675521330373738960869959400915408789464166470557527619376430527479899) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G002082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P03AtanH2_exact : hsum (-q11EdgeS000G002082P03AtanDown ^ 2) 2 4 = q11EdgeS000G002082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G002082P03AtanDown = N3.frac (1355111247) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1355111247 : Int) * (1355111247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1836326491745895009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P03AtanDown ^ 2) = (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) := pow_two q11EdgeS000G002082P03AtanDown
  have hBridge8 : (q11EdgeS000G002082P03AtanDown ^ 2) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P03AtanDown ^ 2)) = N3.frac (-1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P03AtanH2 = N3.frac (303675521330373738960869959400915408789464166470557527619376430527479899) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3878e49ca642856c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P03AtanH3 = N3.frac (1004777627392678149623717794663062129410821659975) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ffbafeac06d049e0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1836326491745895009 : Int) * (1004777627392678149623717794663062129410821659975 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-263585682213537251859707854742223676925660987896161554927063937825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P03AtanDown ^ 2)) * q11EdgeS000G002082P03AtanH3) = N3.frac (-263585682213537251859707854742223676925660987896161554927063937825) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-263585682213537251859707854742223676925660987896161554927063937825 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (303675521330373738960869959400915408789464166470557527619376430527479899 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082P03AtanDown ^ 2)) * q11EdgeS000G002082P03AtanH3)) = N3.frac (303675521330373738960869959400915408789464166470557527619376430527479899) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (303675521330373738960869959400915408789464166470557527619376430527479899 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (303675521330373738960869959400915408789464166470557527619376430527479899 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082P03AtanDown ^ 2)) * q11EdgeS000G002082P03AtanH3)) = q11EdgeS000G002082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P03AtanDown ^ 2) 2 3 q11EdgeS000G002082P03AtanH3 q11EdgeS000G002082P03AtanH2 q11EdgeS000G002082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ecf18ba421440d7a : q11EdgeS000G002082P03AtanH1 = N3.frac (458901791806418884381808943595472163390063323636890021418870535453226287295764814008286725093007) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G002082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P03AtanH1_exact : hsum (-q11EdgeS000G002082P03AtanDown ^ 2) 1 5 = q11EdgeS000G002082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G002082P03AtanDown = N3.frac (1355111247) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1355111247 : Int) * (1355111247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1836326491745895009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P03AtanDown ^ 2) = (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) := pow_two q11EdgeS000G002082P03AtanDown
  have hBridge8 : (q11EdgeS000G002082P03AtanDown ^ 2) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P03AtanDown ^ 2)) = N3.frac (-1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P03AtanH1 = N3.frac (458901791806418884381808943595472163390063323636890021418870535453226287295764814008286725093007) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ecf18ba421440d7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P03AtanH2 = N3.frac (303675521330373738960869959400915408789464166470557527619376430527479899) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3878e49ca642856c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1836326491745895009 : Int) * (303675521330373738960869959400915408789464166470557527619376430527479899 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-557647404713710915500363130849577203825362724032374813061659109577304973226386903011924091 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P03AtanDown ^ 2)) * q11EdgeS000G002082P03AtanH2) = N3.frac (-557647404713710915500363130849577203825362724032374813061659109577304973226386903011924091) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-557647404713710915500363130849577203825362724032374813061659109577304973226386903011924091 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (458901791806418884381808943595472163390063323636890021418870535453226287295764814008286725093007 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082P03AtanDown ^ 2)) * q11EdgeS000G002082P03AtanH2)) = N3.frac (458901791806418884381808943595472163390063323636890021418870535453226287295764814008286725093007) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (458901791806418884381808943595472163390063323636890021418870535453226287295764814008286725093007 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (458901791806418884381808943595472163390063323636890021418870535453226287295764814008286725093007 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082P03AtanDown ^ 2)) * q11EdgeS000G002082P03AtanH2)) = q11EdgeS000G002082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P03AtanDown ^ 2) 1 4 q11EdgeS000G002082P03AtanH2 q11EdgeS000G002082P03AtanH1 q11EdgeS000G002082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b5268c98c922b32c : q11EdgeS000G002082P03AtanH0 = N3.frac (138694780913469432231789766970218304317326447005755361268389832870489337184752317849271313678565430216457385103885958299) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G002082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P03AtanH0_exact : hsum (-q11EdgeS000G002082P03AtanDown ^ 2) 0 6 = q11EdgeS000G002082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G002082P03AtanDown = N3.frac (1355111247) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1355111247 : Int) * (1355111247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1836326491745895009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P03AtanDown ^ 2) = (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) := pow_two q11EdgeS000G002082P03AtanDown
  have hBridge8 : (q11EdgeS000G002082P03AtanDown ^ 2) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P03AtanDown ^ 2)) = N3.frac (-1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P03AtanH0 = N3.frac (138694780913469432231789766970218304317326447005755361268389832870489337184752317849271313678565430216457385103885958299) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b5268c98c922b32c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P03AtanH1 = N3.frac (458901791806418884381808943595472163390063323636890021418870535453226287295764814008286725093007) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ecf18ba421440d7a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1836326491745895009 : Int) * (458901791806418884381808943595472163390063323636890021418870535453226287295764814008286725093007 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-280897839134595432454182287216276554235226283011002788159912455603450917863502906903538629472839181945421994034021 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P03AtanDown ^ 2)) * q11EdgeS000G002082P03AtanH1) = N3.frac (-280897839134595432454182287216276554235226283011002788159912455603450917863502906903538629472839181945421994034021) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-280897839134595432454182287216276554235226283011002788159912455603450917863502906903538629472839181945421994034021 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138694780913469432231789766970218304317326447005755361268389832870489337184752317849271313678565430216457385103885958299 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082P03AtanDown ^ 2)) * q11EdgeS000G002082P03AtanH1)) = N3.frac (138694780913469432231789766970218304317326447005755361268389832870489337184752317849271313678565430216457385103885958299) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138694780913469432231789766970218304317326447005755361268389832870489337184752317849271313678565430216457385103885958299 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138694780913469432231789766970218304317326447005755361268389832870489337184752317849271313678565430216457385103885958299 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082P03AtanDown ^ 2)) * q11EdgeS000G002082P03AtanH1)) = q11EdgeS000G002082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P03AtanDown ^ 2) 0 5 q11EdgeS000G002082P03AtanH1 q11EdgeS000G002082P03AtanH0 q11EdgeS000G002082P03AtanH1_exact hBridge33
theorem q11EdgeS000G002082P03AtanP0_exact : (q11EdgeS000G002082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G002082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G002082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_85ae20f58a1762e0 : q11EdgeS000G002082P03AtanP1 = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G002082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P03AtanP1_exact : (q11EdgeS000G002082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G002082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G002082P03AtanP1 = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_85ae20f58a1762e0
  have hBridge2 : q11EdgeS000G002082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082P03AtanDown = N3.frac (1355111247) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1355111247 : Int) * (1355111247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1836326491745895009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P03AtanDown ^ 2) = (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) := pow_two q11EdgeS000G002082P03AtanDown
  have hBridge10 : (q11EdgeS000G002082P03AtanDown ^ 2) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1836326491745895009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1836326491745895009 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P03AtanP0 * (q11EdgeS000G002082P03AtanDown ^ 2)) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1836326491745895009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1836326491745895009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P03AtanP0 * (q11EdgeS000G002082P03AtanDown ^ 2)) = q11EdgeS000G002082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P03AtanDown ^ 2) 0 q11EdgeS000G002082P03AtanP0 q11EdgeS000G002082P03AtanP1 q11EdgeS000G002082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ac6259ae83c1c254 : q11EdgeS000G002082P03AtanP2 = N3.frac (3372094984287786610619126202451110081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G002082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P03AtanP2_exact : (q11EdgeS000G002082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G002082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G002082P03AtanP2 = N3.frac (3372094984287786610619126202451110081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ac6259ae83c1c254
  have hBridge2 : q11EdgeS000G002082P03AtanP1 = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_85ae20f58a1762e0
  have hBridge3 : q11EdgeS000G002082P03AtanDown = N3.frac (1355111247) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1355111247 : Int) * (1355111247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1836326491745895009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P03AtanDown ^ 2) = (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) := pow_two q11EdgeS000G002082P03AtanDown
  have hBridge10 : (q11EdgeS000G002082P03AtanDown ^ 2) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1836326491745895009 : Int) * (1836326491745895009 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3372094984287786610619126202451110081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P03AtanP1 * (q11EdgeS000G002082P03AtanDown ^ 2)) = N3.frac (3372094984287786610619126202451110081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3372094984287786610619126202451110081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3372094984287786610619126202451110081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P03AtanP1 * (q11EdgeS000G002082P03AtanDown ^ 2)) = q11EdgeS000G002082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P03AtanDown ^ 2) 1 q11EdgeS000G002082P03AtanP1 q11EdgeS000G002082P03AtanP2 q11EdgeS000G002082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d7f3bea911e90a09 : q11EdgeS000G002082P03AtanP3 = N3.frac (6192267352331120139489196809351035208446862346927485729) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G002082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P03AtanP3_exact : (q11EdgeS000G002082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G002082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G002082P03AtanP3 = N3.frac (6192267352331120139489196809351035208446862346927485729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d7f3bea911e90a09
  have hBridge2 : q11EdgeS000G002082P03AtanP2 = N3.frac (3372094984287786610619126202451110081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ac6259ae83c1c254
  have hBridge3 : q11EdgeS000G002082P03AtanDown = N3.frac (1355111247) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1355111247 : Int) * (1355111247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1836326491745895009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P03AtanDown ^ 2) = (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) := pow_two q11EdgeS000G002082P03AtanDown
  have hBridge10 : (q11EdgeS000G002082P03AtanDown ^ 2) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3372094984287786610619126202451110081 : Int) * (1836326491745895009 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (6192267352331120139489196809351035208446862346927485729 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P03AtanP2 * (q11EdgeS000G002082P03AtanDown ^ 2)) = N3.frac (6192267352331120139489196809351035208446862346927485729) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6192267352331120139489196809351035208446862346927485729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (6192267352331120139489196809351035208446862346927485729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P03AtanP2 * (q11EdgeS000G002082P03AtanDown ^ 2)) = q11EdgeS000G002082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P03AtanDown ^ 2) 2 q11EdgeS000G002082P03AtanP2 q11EdgeS000G002082P03AtanP3 q11EdgeS000G002082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c0c5ff7408640b1f : q11EdgeS000G002082P03AtanP4 = N3.frac (11371024583058847828345054336748358181058341984457163766470385029179826561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G002082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P03AtanP4_exact : (q11EdgeS000G002082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G002082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G002082P03AtanP4 = N3.frac (11371024583058847828345054336748358181058341984457163766470385029179826561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c0c5ff7408640b1f
  have hBridge2 : q11EdgeS000G002082P03AtanP3 = N3.frac (6192267352331120139489196809351035208446862346927485729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d7f3bea911e90a09
  have hBridge3 : q11EdgeS000G002082P03AtanDown = N3.frac (1355111247) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1355111247 : Int) * (1355111247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1836326491745895009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P03AtanDown ^ 2) = (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) := pow_two q11EdgeS000G002082P03AtanDown
  have hBridge10 : (q11EdgeS000G002082P03AtanDown ^ 2) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6192267352331120139489196809351035208446862346927485729 : Int) * (1836326491745895009 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (11371024583058847828345054336748358181058341984457163766470385029179826561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P03AtanP3 * (q11EdgeS000G002082P03AtanDown ^ 2)) = N3.frac (11371024583058847828345054336748358181058341984457163766470385029179826561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11371024583058847828345054336748358181058341984457163766470385029179826561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (11371024583058847828345054336748358181058341984457163766470385029179826561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P03AtanP3 * (q11EdgeS000G002082P03AtanDown ^ 2)) = q11EdgeS000G002082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P03AtanDown ^ 2) 3 q11EdgeS000G002082P03AtanP3 q11EdgeS000G002082P03AtanP4 q11EdgeS000G002082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fe52fa99f79926a7 : q11EdgeS000G002082P03AtanP5 = N3.frac (20880913680164782562847744515858509688248413458791935703116659623758625256323279446335534049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G002082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P03AtanP5_exact : (q11EdgeS000G002082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G002082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G002082P03AtanP5 = N3.frac (20880913680164782562847744515858509688248413458791935703116659623758625256323279446335534049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fe52fa99f79926a7
  have hBridge2 : q11EdgeS000G002082P03AtanP4 = N3.frac (11371024583058847828345054336748358181058341984457163766470385029179826561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c0c5ff7408640b1f
  have hBridge3 : q11EdgeS000G002082P03AtanDown = N3.frac (1355111247) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1355111247 : Int) * (1355111247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1836326491745895009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P03AtanDown ^ 2) = (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) := pow_two q11EdgeS000G002082P03AtanDown
  have hBridge10 : (q11EdgeS000G002082P03AtanDown ^ 2) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11371024583058847828345054336748358181058341984457163766470385029179826561 : Int) * (1836326491745895009 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (20880913680164782562847744515858509688248413458791935703116659623758625256323279446335534049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P03AtanP4 * (q11EdgeS000G002082P03AtanDown ^ 2)) = N3.frac (20880913680164782562847744515858509688248413458791935703116659623758625256323279446335534049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20880913680164782562847744515858509688248413458791935703116659623758625256323279446335534049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (20880913680164782562847744515858509688248413458791935703116659623758625256323279446335534049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P03AtanP4 * (q11EdgeS000G002082P03AtanDown ^ 2)) = q11EdgeS000G002082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P03AtanDown ^ 2) 4 q11EdgeS000G002082P03AtanP4 q11EdgeS000G002082P03AtanP5 q11EdgeS000G002082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a7ac462413593591 : q11EdgeS000G002082P03AtanP6 = N3.frac (38344174962745860762806919265269312409596696749743205939883165340941678706041479706694633878345150245498661441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G002082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P03AtanP6_exact : (q11EdgeS000G002082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G002082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G002082P03AtanP6 = N3.frac (38344174962745860762806919265269312409596696749743205939883165340941678706041479706694633878345150245498661441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a7ac462413593591
  have hBridge2 : q11EdgeS000G002082P03AtanP5 = N3.frac (20880913680164782562847744515858509688248413458791935703116659623758625256323279446335534049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fe52fa99f79926a7
  have hBridge3 : q11EdgeS000G002082P03AtanDown = N3.frac (1355111247) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1355111247 : Int) * (1355111247 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1836326491745895009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P03AtanDown ^ 2) = (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanDown) := pow_two q11EdgeS000G002082P03AtanDown
  have hBridge10 : (q11EdgeS000G002082P03AtanDown ^ 2) = N3.frac (1836326491745895009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20880913680164782562847744515858509688248413458791935703116659623758625256323279446335534049 : Int) * (1836326491745895009 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (38344174962745860762806919265269312409596696749743205939883165340941678706041479706694633878345150245498661441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P03AtanP5 * (q11EdgeS000G002082P03AtanDown ^ 2)) = N3.frac (38344174962745860762806919265269312409596696749743205939883165340941678706041479706694633878345150245498661441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38344174962745860762806919265269312409596696749743205939883165340941678706041479706694633878345150245498661441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (38344174962745860762806919265269312409596696749743205939883165340941678706041479706694633878345150245498661441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P03AtanP5 * (q11EdgeS000G002082P03AtanDown ^ 2)) = q11EdgeS000G002082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P03AtanDown ^ 2) 5 q11EdgeS000G002082P03AtanP5 q11EdgeS000G002082P03AtanP6 q11EdgeS000G002082P03AtanP5_exact hBridge19
def q11EdgeS000G002082P03AtanSeries : QI := ⟨((738444878491374106823509532922179364582989298923009179183752894911994019389181166881719496037468117455735818089401218200453380485044361397986215649151431 : Rat) / (715 * 2 ^ 507)), ((738444878763841173898208561906296654873331760457070014529970648528420624003009718598393879908384327549739871649576673821458169242695522494526982872036921 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS000G002082P03AtanShifted : QI := ⟨((738444878491374106823509532922179364582989298923009179183752894911994019389181166881719496037468117455735818089401218200453380485044361397986215649151431 : Rat) / (715 * 2 ^ 507)), ((738444878763841173898208561906296654873331760457070014529970648528420624003009718598393879908384327549739871649576673821458169242695522494526982872036921 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS000G002082P03AtanPositive : QI := ⟨((8961521749668216425701871812689527885683045796265396415825790292432167252448014911187585739445043774943067982193274310397902452718997308701995858150569613768762466569067 : Rat) / (13637542724609375 * 2 ^ 507)), ((8961521749673413322609155644689447620828774442864257541912989563708369131039197289608557899958076598246454450085129725702720616312564635239897900230843864674013075666069 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS000G002082P03AtanValue : QI := ⟨((431099652293 : Rat) / 274877906944), ((862199304587 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6e46277e76ee5af7 : q11EdgeS000G002082P03AtanSeries.lo = N3.frac (738444878491374106823509532922179364582989298923009179183752894911994019389181166881719496037468117455735818089401218200453380485044361397986215649151431) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6df0c70f9462ceb8 : q11EdgeS000G002082P03AtanSeries.hi = N3.frac (738444878763841173898208561906296654873331760457070014529970648528420624003009718598393879908384327549739871649576673821458169242695522494526982872036921) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P03AtanSeries_exact : atser q11EdgeS000G002082P03AtanRatio = q11EdgeS000G002082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G002082P03AtanRatio q11EdgeS000G002082P03AtanDown q11EdgeS000G002082P03AtanUp q11EdgeS000G002082P03AtanH0 q11EdgeS000G002082P03AtanP6 q11EdgeS000G002082P03AtanSeries
    q11EdgeS000G002082P03AtanDown_exact q11EdgeS000G002082P03AtanUp_exact q11EdgeS000G002082P03AtanH0_exact q11EdgeS000G002082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P03AtanDown = N3.frac (1355111247) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G002082P03AtanUp = N3.frac (2710222495) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G002082P03AtanH0 = N3.frac (138694780913469432231789766970218304317326447005755361268389832870489337184752317849271313678565430216457385103885958299) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b5268c98c922b32c
  have hBridge7 : q11EdgeS000G002082P03AtanP6 = N3.frac (38344174962745860762806919265269312409596696749743205939883165340941678706041479706694633878345150245498661441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a7ac462413593591
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (1355111247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1355111247 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G002082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (1355111247 : Int) * (138694780913469432231789766970218304317326447005755361268389832870489337184752317849271313678565430216457385103885958299 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (187946857516043361408002624160851938225677725308048563785343248103250395212633182826866407920288957311715047050486125496347888853 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanH0) = N3.frac (187946857516043361408002624160851938225677725308048563785343248103250395212633182826866407920288957311715047050486125496347888853) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1355111247 : Int) * (38344174962745860762806919265269312409596696749743205939883165340941678706041479706694633878345150245498661441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (51960622748952721922375655585787421730201154499625362730972883219470658385617215999064159563092742845580047242144326927 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanP6) = N3.frac (51960622748952721922375655585787421730201154499625362730972883219470658385617215999064159563092742845580047242144326927) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (51960622748952721922375655585787421730201154499625362730972883219470658385617215999064159563092742845580047242144326927 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (51960622748952721922375655585787421730201154499625362730972883219470658385617215999064159563092742845580047242144326927 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanP6) / (13 : Rat)) = N3.frac (51960622748952721922375655585787421730201154499625362730972883219470658385617215999064159563092742845580047242144326927) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((187946857516043361408002624160851938225677725308048563785343248103250395212633182826866407920288957311715047050486125496347888853 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (51960622748952721922375655585787421730201154499625362730972883219470658385617215999064159563092742845580047242144326927 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (738444878491374106823509532922179364582989298923009179183752894911994019389181166881719496037468117455735818089401218200453380485044361397986215649151431 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanH0) - ((q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanP6) / (13 : Rat))) = N3.frac (738444878491374106823509532922179364582989298923009179183752894911994019389181166881719496037468117455735818089401218200453380485044361397986215649151431) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((187946857516043361408002624160851938225677725308048563785343248103250395212633182826866407920288957311715047050486125496347888853 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (51960622748952721922375655585787421730201154499625362730972883219470658385617215999064159563092742845580047242144326927 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (738444878491374106823509532922185080251491683722420640505867331528384341516176125671619903054622259228158235983161115258005320686757375203182851525113401 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanH0) + ((q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanP6) / (13 : Rat))) = N3.frac (738444878491374106823509532922185080251491683722420640505867331528384341516176125671619903054622259228158235983161115258005320686757375203182851525113401) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2710222495 : Int) * 549755813888 - (1355111247 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G002082P03AtanUp - q11EdgeS000G002082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((738444878491374106823509532922185080251491683722420640505867331528384341516176125671619903054622259228158235983161115258005320686757375203182851525113401 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (738444878763841173898208561906296654873331760457070014529970648528420624003009718598393879908384327549739871649576673821458169242695522494526982872036921 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanH0) + ((q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G002082P03AtanUp - q11EdgeS000G002082P03AtanDown)) = N3.frac (738444878763841173898208561906296654873331760457070014529970648528420624003009718598393879908384327549739871649576673821458169242695522494526982872036921) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G002082P03AtanSeries.lo = N3.frac (738444878491374106823509532922179364582989298923009179183752894911994019389181166881719496037468117455735818089401218200453380485044361397986215649151431) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e46277e76ee5af7
  have hBridge52 : q11EdgeS000G002082P03AtanSeries.hi = N3.frac (738444878763841173898208561906296654873331760457070014529970648528420624003009718598393879908384327549739871649576673821458169242695522494526982872036921) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6df0c70f9462ceb8
  have hInt53 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (738444878491374106823509532922179364582989298923009179183752894911994019389181166881719496037468117455735818089401218200453380485044361397986215649151431 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (738444878491374106823509532922179364582989298923009179183752894911994019389181166881719496037468117455735818089401218200453380485044361397986215649151431 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanH0) - ((q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanP6) / (13 : Rat))) = q11EdgeS000G002082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (738444878763841173898208561906296654873331760457070014529970648528420624003009718598393879908384327549739871649576673821458169242695522494526982872036921 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (738444878763841173898208561906296654873331760457070014529970648528420624003009718598393879908384327549739871649576673821458169242695522494526982872036921 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanH0) + ((q11EdgeS000G002082P03AtanDown * q11EdgeS000G002082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G002082P03AtanUp - q11EdgeS000G002082P03AtanDown)) = q11EdgeS000G002082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bfd8ff28e72eb049 : q11EdgeS000G002082P03AtanShifted.lo = N3.frac (738444878491374106823509532922179364582989298923009179183752894911994019389181166881719496037468117455735818089401218200453380485044361397986215649151431) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_541faafa9b779968 : q11EdgeS000G002082P03AtanShifted.hi = N3.frac (738444878763841173898208561906296654873331760457070014529970648528420624003009718598393879908384327549739871649576673821458169242695522494526982872036921) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P03AtanShifted_exact : atanS q11EdgeS000G002082P03AtanReduced = q11EdgeS000G002082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G002082P03AtanReduced q11EdgeS000G002082P03AtanRatio q11EdgeS000G002082P03AtanIndex q11EdgeS000G002082P03AtanSeries q11EdgeS000G002082P03AtanShifted
    q11EdgeS000G002082P03AtanIndex_exact q11EdgeS000G002082P03AtanRatio_exact q11EdgeS000G002082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P03AtanSeries.lo = N3.frac (738444878491374106823509532922179364582989298923009179183752894911994019389181166881719496037468117455735818089401218200453380485044361397986215649151431) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e46277e76ee5af7
  have hBridge5 : q11EdgeS000G002082P03AtanSeries.hi = N3.frac (738444878763841173898208561906296654873331760457070014529970648528420624003009718598393879908384327549739871649576673821458169242695522494526982872036921) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6df0c70f9462ceb8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (738444878491374106823509532922179364582989298923009179183752894911994019389181166881719496037468117455735818089401218200453380485044361397986215649151431 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (738444878491374106823509532922179364582989298923009179183752894911994019389181166881719496037468117455735818089401218200453380485044361397986215649151431 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G002082P03AtanSeries.lo) = N3.frac (738444878491374106823509532922179364582989298923009179183752894911994019389181166881719496037468117455735818089401218200453380485044361397986215649151431) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (738444878763841173898208561906296654873331760457070014529970648528420624003009718598393879908384327549739871649576673821458169242695522494526982872036921 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (738444878763841173898208561906296654873331760457070014529970648528420624003009718598393879908384327549739871649576673821458169242695522494526982872036921 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G002082P03AtanSeries.hi) = N3.frac (738444878763841173898208561906296654873331760457070014529970648528420624003009718598393879908384327549739871649576673821458169242695522494526982872036921) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G002082P03AtanShifted.lo = N3.frac (738444878491374106823509532922179364582989298923009179183752894911994019389181166881719496037468117455735818089401218200453380485044361397986215649151431) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bfd8ff28e72eb049
  have hBridge17 : q11EdgeS000G002082P03AtanShifted.hi = N3.frac (738444878763841173898208561906296654873331760457070014529970648528420624003009718598393879908384327549739871649576673821458169242695522494526982872036921) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_541faafa9b779968
  have hInt18 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (738444878491374106823509532922179364582989298923009179183752894911994019389181166881719496037468117455735818089401218200453380485044361397986215649151431 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (738444878491374106823509532922179364582989298923009179183752894911994019389181166881719496037468117455735818089401218200453380485044361397986215649151431 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G002082P03AtanSeries.lo) = q11EdgeS000G002082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (738444878763841173898208561906296654873331760457070014529970648528420624003009718598393879908384327549739871649576673821458169242695522494526982872036921 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (738444878763841173898208561906296654873331760457070014529970648528420624003009718598393879908384327549739871649576673821458169242695522494526982872036921 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G002082P03AtanSeries.hi) = q11EdgeS000G002082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G002082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2f5698a3b062137e : q11EdgeS000G002082P03AtanPositive.lo = N3.frac (8961521749668216425701871812689527885683045796265396415825790292432167252448014911187585739445043774943067982193274310397902452718997308701995858150569613768762466569067) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_155bb6aae4383bac : q11EdgeS000G002082P03AtanPositive.hi = N3.frac (8961521749673413322609155644689447620828774442864257541912989563708369131039197289608557899958076598246454450085129725702720616312564635239897900230843864674013075666069) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P03AtanPositive_exact : atanP q11EdgeS000G002082P03AtanMagnitude = q11EdgeS000G002082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G002082P03AtanMagnitude q11EdgeS000G002082P03AtanReduced q11EdgeS000G002082P03AtanShifted q11EdgeS000G002082P03AtanPositive
    q11EdgeS000G002082P03AtanReduced_exact q11EdgeS000G002082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P03AtanMagnitude = N3.frac (556686609314124452751) (1372195193750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1372195193750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1372195193749999999 rfl
  have hInt7 : (1 : Int) * 1372195193750000000 < (556686609314124452751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 555314414120374452750 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G002082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G002082P03AtanShifted.lo = N3.frac (738444878491374106823509532922179364582989298923009179183752894911994019389181166881719496037468117455735818089401218200453380485044361397986215649151431) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bfd8ff28e72eb049
  have hBridge24 : q11EdgeS000G002082P03AtanShifted.hi = N3.frac (738444878763841173898208561906296654873331760457070014529970648528420624003009718598393879908384327549739871649576673821458169242695522494526982872036921) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_541faafa9b779968
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (738444878763841173898208561906296654873331760457070014529970648528420624003009718598393879908384327549739871649576673821458169242695522494526982872036921 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8961521749668216425701871812689527885683045796265396415825790292432167252448014911187585739445043774943067982193274310397902452718997308701995858150569613768762466569067 : Int) * 100000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082P03AtanShifted.hi) = N3.frac (8961521749668216425701871812689527885683045796265396415825790292432167252448014911187585739445043774943067982193274310397902452718997308701995858150569613768762466569067) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (738444878491374106823509532922179364582989298923009179183752894911994019389181166881719496037468117455735818089401218200453380485044361397986215649151431 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8961521749673413322609155644689447620828774442864257541912989563708369131039197289608557899958076598246454450085129725702720616312564635239897900230843864674013075666069 : Int) * 200000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082P03AtanShifted.lo) = N3.frac (8961521749673413322609155644689447620828774442864257541912989563708369131039197289608557899958076598246454450085129725702720616312564635239897900230843864674013075666069) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G002082P03AtanPositive.lo = N3.frac (8961521749668216425701871812689527885683045796265396415825790292432167252448014911187585739445043774943067982193274310397902452718997308701995858150569613768762466569067) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f5698a3b062137e
  have hBridge46 : q11EdgeS000G002082P03AtanPositive.hi = N3.frac (8961521749673413322609155644689447620828774442864257541912989563708369131039197289608557899958076598246454450085129725702720616312564635239897900230843864674013075666069) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_155bb6aae4383bac
  have hInt47 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (8961521749668216425701871812689527885683045796265396415825790292432167252448014911187585739445043774943067982193274310397902452718997308701995858150569613768762466569067 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8961521749668216425701871812689527885683045796265396415825790292432167252448014911187585739445043774943067982193274310397902452718997308701995858150569613768762466569067 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082P03AtanShifted.hi) = q11EdgeS000G002082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (8961521749673413322609155644689447620828774442864257541912989563708369131039197289608557899958076598246454450085129725702720616312564635239897900230843864674013075666069 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8961521749673413322609155644689447620828774442864257541912989563708369131039197289608557899958076598246454450085129725702720616312564635239897900230843864674013075666069 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082P03AtanShifted.lo) = q11EdgeS000G002082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G002082P03AtanValue_exact : atanI q11EdgeS000G002082P03AtanArgument = q11EdgeS000G002082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G002082P03AtanArgument q11EdgeS000G002082P03AtanMagnitude q11EdgeS000G002082P03AtanPositive q11EdgeS000G002082P03AtanValue
    q11EdgeS000G002082P03AtanMagnitude_exact q11EdgeS000G002082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P03AtanArgument = N3.frac (556686609314124452751) (1372195193750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1372195193750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1372195193749999999 rfl
  have hInt7 : (0 : Int) * 1372195193750000000 ≤ (556686609314124452751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556686609314124452751 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G002082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082P03AtanPositive.lo = N3.frac (8961521749668216425701871812689527885683045796265396415825790292432167252448014911187585739445043774943067982193274310397902452718997308701995858150569613768762466569067) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f5698a3b062137e
  have hBridge10 : q11EdgeS000G002082P03AtanPositive.hi = N3.frac (8961521749673413322609155644689447620828774442864257541912989563708369131039197289608557899958076598246454450085129725702720616312564635239897900230843864674013075666069) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_155bb6aae4383bac
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1724398609172 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) ≤ (8961521749668216425701871812689527885683045796265396415825790292432167252448014911187585739445043774943067982193274310397902452718997308701995858150569613768762466569067 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4612583674607179486594060753518158413719791819875787001759507939533974892520441992622072781839879895308226896923371131611998939581944456807631581026841678447639099604992 rfl
  have hInt13 : (8961521749668216425701871812689527885683045796265396415825790292432167252448014911187585739445043774943067982193274310397902452718997308701995858150569613768762466569067 : Int) * 1099511627776 < ((1724398609172 : Int)+1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1101464871891212693726814815895253192322442220458176192773092959364305538215256998446135509207535808702720317801251550935829035101424820617001957123558321552360900395007 rfl
  have hBridge14 : (rdn q11EdgeS000G002082P03AtanPositive.lo) = N3.frac (1724398609172) 1099511627776 := root129_rdn_cert (1724398609172 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1724398609174 : Int)-1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) < (8961521749673413322609155644689447620828774442864257541912989563708369131039197289608557899958076598246454450085129725702720616312564635239897900230843864674013075666069 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4612583706020493579351850675531647603184800631446672285004635461215756999915059783618135303615904996282386496839870717518443849235772027099788916207580431907781601132543 rfl
  have hInt17 : (8961521749673413322609155644689447620828774442864257541912989563708369131039197289608557899958076598246454450085129725702720616312564635239897900230843864674013075666069 : Int) * 1099511627776 ≤ (1724398609174 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1101464840477898600969024893881764002857433408887290909527965437682523430820639207450072987431510707728560717884751965029384125447597250324844621942819568092218398867456 rfl
  have hBridge18 : (rup q11EdgeS000G002082P03AtanPositive.hi) = N3.frac (1724398609174) 1099511627776 := root129_rup_cert (1724398609174 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G002082P03AtanValue.lo = N3.frac (431099652293) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G002082P03AtanValue.hi = N3.frac (862199304587) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724398609172 : Int) * 274877906944 = (431099652293 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G002082P03AtanPositive.lo) = q11EdgeS000G002082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724398609174 : Int) * 549755813888 = (862199304587 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G002082P03AtanPositive.hi) = q11EdgeS000G002082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G002082P03 : EV := ⟨⟨((-102520369305 : Rat) / 137438953472), ((-820162954433 : Rat) / 1099511627776)⟩, ⟨((1269710163535 : Rat) / 2199023255552), ((1269710163541 : Rat) / 2199023255552)⟩, ⟨((431099652293 : Rat) / 274877906944), ((862199304587 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G002082P03AtU_exact : edge q11EdgeS000G002082P03U q11EdgeS000G002082Y = q11EdgeS000G002082P03 := by
  refine q11Edge082_exact q11EdgeS000G002082P03U q11EdgeS000G002082Y q11EdgeS000G002082P03LogArgument q11EdgeS000G002082P03AtanArgument q11EdgeS000G002082P03LogValue q11EdgeS000G002082P03AtanValue q11EdgeS000G002082P03
    q11EdgeS000G002082P03LogArgument_exact q11EdgeS000G002082P03AtanArgument_exact q11EdgeS000G002082P03LogValue_exact q11EdgeS000G002082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P03U = N3.frac (556686609314124452751) (312501148975587651250) := rfl
  have hBridge5 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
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
  have hInt17 : 0 < (312501148975587651250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312501148975587651249 rfl
  have hInt18 : (0 : Int) * 312501148975587651250 ≤ (556686609314124452751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556686609314124452751 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G002082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000919180470121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000919180470120 rfl
  have hInt22 : (0 : Int) * 250000919180470121 ≤ (1097756155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097756155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G002082P03LogValue.lo = N3.frac (1269710163535) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G002082P03LogValue.hi = N3.frac (1269710163541) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1269710163535 : Int) * (2199023255552 : Int) = (1269710163535 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P03LogValue.lo) = N3.frac (1269710163535) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1269710163541 : Int) * (2199023255552 : Int) = (1269710163541 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P03LogValue.hi) = N3.frac (1269710163541) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G002082P03AtanValue.lo = N3.frac (431099652293) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G002082P03AtanValue.hi = N3.frac (862199304587) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1269710163535 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929313092017 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P03LogValue.lo) - (1 : Rat)) = N3.frac (-929313092017) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312501148975587651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687197293984037306624104202240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (556686609314124452751 : Int) * (-929313092017 : Int) * (687197293984037306624104202240000 : Int) = (-517336154186168666817179831788767 : Int) * 312501148975587651250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P03LogValue.lo) - (1 : Rat))) = N3.frac (-517336154186168666817179831788767) (687197293984037306624104202240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073745771850058291600162816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1097756155000000 : Int) * (431099652293 : Int) * (1073745771850058291600162816 : Int) = (7394410886296884584609375 : Int) * 250000919180470121 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G002082Y * q11EdgeS000G002082P03AtanValue.lo) = N3.frac (7394410886296884584609375) (1073745771850058291600162816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687197293984037306624104202240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073745771850058291600162816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687197293984037306624104202240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-517336154186168666817179831788767 : Int) * 1073745771850058291600162816 + (7394410886296884584609375 : Int) * 687197293984037306624104202240000) * (687197293984037306624104202240000 : Int) = (-512603731218938660683029831788767 : Int) * 687197293984037306624104202240000 * 1073745771850058291600162816 := rfl
  have hBridge57 : ((q11EdgeS000G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P03AtanValue.lo)) = N3.frac (-512603731218938660683029831788767) (687197293984037306624104202240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1269710163541 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929313092011 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P03LogValue.hi) - (1 : Rat)) = N3.frac (-929313092011) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312501148975587651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687197293984037306624104202240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (556686609314124452751 : Int) * (-929313092011 : Int) * (687197293984037306624104202240000 : Int) = (-517336154182828547161295085072261 : Int) * 312501148975587651250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P03LogValue.hi) - (1 : Rat))) = N3.frac (-517336154182828547161295085072261) (687197293984037306624104202240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147491543700116583200325632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1097756155000000 : Int) * (862199304587 : Int) * (2147491543700116583200325632 : Int) = (14788821772610921609140625 : Int) * 250000919180470121 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G002082Y * q11EdgeS000G002082P03AtanValue.hi) = N3.frac (14788821772610921609140625) (2147491543700116583200325632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687197293984037306624104202240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147491543700116583200325632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687197293984037306624104202240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-517336154182828547161295085072261 : Int) * 2147491543700116583200325632 + (14788821772610921609140625 : Int) * 687197293984037306624104202240000) * (687197293984037306624104202240000 : Int) = (-512603731215593052246370085072261 : Int) * 687197293984037306624104202240000 * 2147491543700116583200325632 := rfl
  have hBridge77 : ((q11EdgeS000G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P03AtanValue.hi)) = N3.frac (-512603731215593052246370085072261) (687197293984037306624104202240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687197293984037306624104202240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-820162954440 : Int) * 687197293984037306624104202240000 ≤ (-512603731218938660683029831788767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 534840153310022697942991983607808 rfl
  have hInt80 : (-512603731218938660683029831788767 : Int) * 1099511627776 < ((-820162954440 : Int)+1) * 687197293984037306624104202240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152357140674014608681112218632191 rfl
  have hBridge81 : (rdn ((q11EdgeS000G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P03AtanValue.lo))) = N3.frac (-820162954440) 1099511627776 := root129_rdn_cert (-820162954440 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687197293984037306624104202240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-820162954433 : Int)-1) * 687197293984037306624104202240000 < (-512603731215593052246370085072261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90191767498675562719750037438463 rfl
  have hInt84 : (-512603731215593052246370085072261 : Int) * 1099511627776 ≤ (-820162954433 : Int) * 687197293984037306624104202240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 597005526485361743904354164801536 rfl
  have hBridge85 : (rup ((q11EdgeS000G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P03AtanValue.hi))) = N3.frac (-820162954433) 1099511627776 := root129_rup_cert (-820162954433 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G002082P03.g.lo = N3.frac (-102520369305) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-820162954440 : Int) * 137438953472 = (-102520369305 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P03AtanValue.lo))) = q11EdgeS000G002082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G002082P03.g.hi = N3.frac (-820162954433) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-820162954433 : Int) * 1099511627776 = (-820162954433 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P03AtanValue.hi))) = q11EdgeS000G002082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G002082P03.l.lo = N3.frac (1269710163535) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1269710163535 : Int) * 2199023255552 = (1269710163535 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P03LogValue.lo) = q11EdgeS000G002082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G002082P03.l.hi = N3.frac (1269710163541) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1269710163541 : Int) * 2199023255552 = (1269710163541 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P03LogValue.hi) = q11EdgeS000G002082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G002082P03.a.lo = N3.frac (431099652293) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (431099652293 : Int) * 274877906944 = (431099652293 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G002082P03AtanValue.lo = q11EdgeS000G002082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G002082P03.a.hi = N3.frac (862199304587) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (862199304587 : Int) * 549755813888 = (862199304587 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G002082P03AtanValue.hi = q11EdgeS000G002082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G002082P03_exact : edge (q11EdgeS000G002082X - pinnedEdge 3) q11EdgeS000G002082Y = q11EdgeS000G002082P03 := by
  rw [q11EdgeS000G002082P03U_exact]
  exact q11EdgeS000G002082P03AtU_exact

end Li2Lean.P0.Q11Data
end
