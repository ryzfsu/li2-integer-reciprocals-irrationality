/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G037.Coordinates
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
def q11EdgeS003G037082P04U : Rat := ((8035025187465037298251 : Rat) / 5274355490485406245000)
def q11EdgeS003G037082P04LogArgument : Rat := ((71755367901470152224921191784638589527659001 : Rat) / 27818825840013550286627689322685000025000000)
def q11EdgeS003G037082P04AtanArgument : Rat := ((8035025187465037298251 : Rat) / 2682114490150000000000)
theorem q11EdgeS003G037082P04U_exact : q11EdgeS003G037082X - pinnedEdge 4 = q11EdgeS003G037082P04U := by
  have hBridge1 : q11EdgeS003G037082X = N3.frac (11990791805329091982001) (5274355490485406245000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11990791805329091982001 : Int) * 32 - (24 : Int) * 5274355490485406245000) * (5274355490485406245000 : Int) = (8035025187465037298251 : Int) * 5274355490485406245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G037082X - pinnedEdge 4) = N3.frac (8035025187465037298251) (5274355490485406245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G037082P04U = N3.frac (8035025187465037298251) (5274355490485406245000) := rfl
  have hInt9 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8035025187465037298251 : Int) * 5274355490485406245000 = (8035025187465037298251 : Int) * 5274355490485406245000 := rfl
  have hBridge12 : (q11EdgeS003G037082X - pinnedEdge 4) = q11EdgeS003G037082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G037082P04LogArgument_exact : q11EdgeS003G037082P04U ^ 2 + q11EdgeS003G037082Y ^ 2 = q11EdgeS003G037082P04LogArgument := by
  have hBridge1 : q11EdgeS003G037082P04U = N3.frac (8035025187465037298251) (5274355490485406245000) := rfl
  have hInt2 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8035025187465037298251 : Int) * (8035025187465037298251 : Int) * (27818825840013550286627689322685000025000000 : Int) = (64561629763197557777898691784638589527659001 : Int) * 5274355490485406245000 * 5274355490485406245000 := rfl
  have hBridge6 : (q11EdgeS003G037082P04U * q11EdgeS003G037082P04U) = N3.frac (64561629763197557777898691784638589527659001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P04U ^ 2) = (q11EdgeS003G037082P04U * q11EdgeS003G037082P04U) := pow_two q11EdgeS003G037082P04U
  have hBridge8 : (q11EdgeS003G037082P04U ^ 2) = N3.frac (64561629763197557777898691784638589527659001) (27818825840013550286627689322685000025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt10 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1112753033600542011465107572907400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (536422898030000000 : Int) * (536422898030000000 : Int) * (1112753033600542011465107572907400001 : Int) = (287749525530903777880900000000000000 : Int) * 1054871098097081249 * 1054871098097081249 := rfl
  have hBridge14 : (q11EdgeS003G037082Y * q11EdgeS003G037082Y) = N3.frac (287749525530903777880900000000000000) (1112753033600542011465107572907400001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G037082Y ^ 2) = (q11EdgeS003G037082Y * q11EdgeS003G037082Y) := pow_two q11EdgeS003G037082Y
  have hBridge16 : (q11EdgeS003G037082Y ^ 2) = N3.frac (287749525530903777880900000000000000) (1112753033600542011465107572907400001) := hBridge15.trans hBridge14
  have hInt17 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1112753033600542011465107572907400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((64561629763197557777898691784638589527659001 : Int) * 1112753033600542011465107572907400001 + (287749525530903777880900000000000000 : Int) * 27818825840013550286627689322685000025000000) * (27818825840013550286627689322685000025000000 : Int) = (71755367901470152224921191784638589527659001 : Int) * 27818825840013550286627689322685000025000000 * 1112753033600542011465107572907400001 := rfl
  have hBridge21 : ((q11EdgeS003G037082P04U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = N3.frac (71755367901470152224921191784638589527659001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G037082P04LogArgument = N3.frac (71755367901470152224921191784638589527659001) (27818825840013550286627689322685000025000000) := rfl
  have hInt23 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71755367901470152224921191784638589527659001 : Int) * 27818825840013550286627689322685000025000000 = (71755367901470152224921191784638589527659001 : Int) * 27818825840013550286627689322685000025000000 := rfl
  have hBridge26 : ((q11EdgeS003G037082P04U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = q11EdgeS003G037082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G037082P04AtanArgument_exact : q11EdgeS003G037082P04U / q11EdgeS003G037082Y = q11EdgeS003G037082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G037082P04U = N3.frac (8035025187465037298251) (5274355490485406245000) := rfl
  have hBridge2 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (536422898030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8035025187465037298251 : Int) * 1054871098097081249 * (2682114490150000000000 : Int) = (8035025187465037298251 : Int) * 5274355490485406245000 * (536422898030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G037082P04U / q11EdgeS003G037082Y) = N3.frac (8035025187465037298251) (2682114490150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G037082P04AtanArgument = N3.frac (8035025187465037298251) (2682114490150000000000) := rfl
  have hInt10 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8035025187465037298251 : Int) * 2682114490150000000000 = (8035025187465037298251 : Int) * 2682114490150000000000 := rfl
  have hBridge13 : (q11EdgeS003G037082P04U / q11EdgeS003G037082Y) = q11EdgeS003G037082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G037082P04LogK : Int := 1
def q11EdgeS003G037082P04LogDown : Rat := ((177253754833 : Rat) / 137438953472)
def q11EdgeS003G037082P04LogUp : Rat := ((1418030038665 : Rat) / 1099511627776)
def q11EdgeS003G037082P04LogY : Rat := ((39814801361 : Rat) / 314692708305)
theorem q11EdgeS003G037082P04LogK_exact : logRed q11EdgeS003G037082P04LogArgument = q11EdgeS003G037082P04LogK := by
  have hBridge1 : q11EdgeS003G037082P04LogArgument = N3.frac (71755367901470152224921191784638589527659001) (27818825840013550286627689322685000025000000) := rfl
  have hInt2 : (27818825840013550286627689322685000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7926928248994222781113288960478238471658999 : Int) * 71755367901470152224921191784638589527659001 + (20446572982853829711129284903985175741710609 : Int) * 27818825840013550286627689322685000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G037082P04LogArgument.num = (71755367901470152224921191784638589527659001 : Int) ∧ q11EdgeS003G037082P04LogArgument.den = (27818825840013550286627689322685000025000000 : Nat) := N3.canonical hInt2 (-7926928248994222781113288960478238471658999) (20446572982853829711129284903985175741710609) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 71755367901470152224921191784638589527659001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (71755367901470152224921191784638589527659001 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 71755367901470152224921191784638589527659001 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27818825840013550286627689322685000025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27818825840013550286627689322685000025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27818825840013550286627689322685000025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (55637651680027100573255378645370000050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71755367901470152224921191784638589527659001 : Int) * 1 * (55637651680027100573255378645370000050000000 : Int) = (71755367901470152224921191784638589527659001 : Int) * 27818825840013550286627689322685000025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G037082P04LogArgument / pow2z (1 : Int)) = N3.frac (71755367901470152224921191784638589527659001) (55637651680027100573255378645370000050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (55637651680027100573255378645370000050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55637651680027100573255378645370000049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (71755367901470152224921191784638589527659001 : Int) * 3 ≤ (4 : Int) * 55637651680027100573255378645370000050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7284503015697945618257939227564231617022997 rfl
  have hBridge42 : (q11EdgeS003G037082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (55637651680027100573255378645370000050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55637651680027100573255378645370000049999999 rfl
  have hInt45 : (2 : Int) * 55637651680027100573255378645370000050000000 ≤ (71755367901470152224921191784638589527659001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103990800344356255528252818063175768482977003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G037082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G037082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G037082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 71755367901470152224921191784638589527659001 : Int) - (Nat.log2 27818825840013550286627689322685000025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G037082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G037082P04LogDown_exact : rdn (q11EdgeS003G037082P04LogArgument / pow2z q11EdgeS003G037082P04LogK) = q11EdgeS003G037082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G037082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G037082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P04LogArgument = N3.frac (71755367901470152224921191784638589527659001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55637651680027100573255378645370000050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71755367901470152224921191784638589527659001 : Int) * 1 * (55637651680027100573255378645370000050000000 : Int) = (71755367901470152224921191784638589527659001 : Int) * 27818825840013550286627689322685000025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P04LogArgument / pow2z q11EdgeS003G037082P04LogK) = N3.frac (71755367901470152224921191784638589527659001) (55637651680027100573255378645370000050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (55637651680027100573255378645370000050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1418030038664 : Int) * 55637651680027100573255378645370000050000000 ≤ (71755367901470152224921191784638589527659001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8194273840466507605872887933873230968011776 rfl
  have hInt18 : (71755367901470152224921191784638589527659001 : Int) * 1099511627776 < ((1418030038664 : Int)+1) * 55637651680027100573255378645370000050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47443377839560592967382490711496769081988223 rfl
  have hBridge19 : (rdn (q11EdgeS003G037082P04LogArgument / pow2z q11EdgeS003G037082P04LogK)) = N3.frac (1418030038664) 1099511627776 := root129_rdn_cert (1418030038664 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082P04LogDown = N3.frac (177253754833) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1418030038664 : Int) * 137438953472 = (177253754833 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G037082P04LogArgument / pow2z q11EdgeS003G037082P04LogK)) = q11EdgeS003G037082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082P04LogUp_exact : rup (q11EdgeS003G037082P04LogArgument / pow2z q11EdgeS003G037082P04LogK) = q11EdgeS003G037082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G037082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G037082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P04LogArgument = N3.frac (71755367901470152224921191784638589527659001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55637651680027100573255378645370000050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71755367901470152224921191784638589527659001 : Int) * 1 * (55637651680027100573255378645370000050000000 : Int) = (71755367901470152224921191784638589527659001 : Int) * 27818825840013550286627689322685000025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P04LogArgument / pow2z q11EdgeS003G037082P04LogK) = N3.frac (71755367901470152224921191784638589527659001) (55637651680027100573255378645370000050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (55637651680027100573255378645370000050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1418030038665 : Int)-1) * 55637651680027100573255378645370000050000000 < (71755367901470152224921191784638589527659001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8194273840466507605872887933873230968011775 rfl
  have hInt18 : (71755367901470152224921191784638589527659001 : Int) * 1099511627776 ≤ (1418030038665 : Int) * 55637651680027100573255378645370000050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47443377839560592967382490711496769081988224 rfl
  have hBridge19 : (rup (q11EdgeS003G037082P04LogArgument / pow2z q11EdgeS003G037082P04LogK)) = N3.frac (1418030038665) 1099511627776 := root129_rup_cert (1418030038665 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082P04LogUp = N3.frac (1418030038665) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1418030038665 : Int) * 1099511627776 = (1418030038665 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G037082P04LogArgument / pow2z q11EdgeS003G037082P04LogK)) = q11EdgeS003G037082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082P04LogY_exact : logCoordinate q11EdgeS003G037082P04LogDown = q11EdgeS003G037082P04LogY := by
  have hBridge1 : q11EdgeS003G037082P04LogDown = N3.frac (177253754833) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((177253754833 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (39814801361 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G037082P04LogDown - (1 : Rat)) = N3.frac (39814801361) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((177253754833 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (314692708305 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G037082P04LogDown + (1 : Rat)) = N3.frac (314692708305) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39814801361 : Int) * 137438953472 * (314692708305 : Int) = (39814801361 : Int) * 137438953472 * (314692708305 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G037082P04LogDown - (1 : Rat)) / (q11EdgeS003G037082P04LogDown + (1 : Rat))) = N3.frac (39814801361) (314692708305) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G037082P04LogDown = ((q11EdgeS003G037082P04LogDown - (1 : Rat)) / (q11EdgeS003G037082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G037082P04LogDown = N3.frac (39814801361) (314692708305) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G037082P04LogY = N3.frac (39814801361) (314692708305) := rfl
  have hInt23 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39814801361 : Int) * 314692708305 = (39814801361 : Int) * 314692708305 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G037082P04LogDown = q11EdgeS003G037082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G037082P04LogH0 : Rat := ((81931051975316412500546163779072706939455395083732205264290931443253856696500874737527938247703192302225746841893948 : Rat) / 81492007473586374392329843914140729621009951656813235902984416666515264630515096955100313449539623702836232939453125)
def q11EdgeS003G037082P04LogH1 : Rat := ((276961521312219589137556939306880882906017323922082553498806083477007858900864334089989712663 : Rat) / 822889756594647112439573397085289888801649209845378869596092298089003615697553238085426953125)
def q11EdgeS003G037082P04LogH2 : Rat := ((1681115843850655383125148859539364179132036237799943914035677979727328 : Rat) / 8309373796293805369392880153255139506632582053926001070581827786453125)
def q11EdgeS003G037082P04LogH3 : Rat := ((12137812999067922835217086974416153374102738943 : Rat) / 83906370608214796993707257027286320224403233125)
def q11EdgeS003G037082P04LogH4 : Rat := ((13624857690499221762644 : Rat) / 121038500807077108411475)
def q11EdgeS003G037082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082P04LogP1 : Rat := ((1585218407415887452321 : Rat) / 99031500660335815973025)
def q11EdgeS003G037082P04LogP2 : Rat := ((2512917399210162538492130518292052048287041 : Rat) / 9807238123038093155108640431760738727527650625)
def q11EdgeS003G037082P04LogP3 : Rat := ((3983522917543607732530199118028817366906565027348914153609672161 : Rat) / 971225508657717510708258719211639682593418681627714410847226624390625)
def q11EdgeS003G037082P04LogP4 : Rat := ((6314753855253167400233932300575426952853405564679327953838335398943132127902328535681 : Rat) / 96181919601971740415015072386592324665127829722187140602140658218195227808804923932062890625)
def q11EdgeS003G037082P04LogP5 : Rat := ((10010264049647761500798618181413044541449044391484938746497225662700604597553817869556260412794909634765601 : Rat) / 9525039834575030773129462275678786579079085258588560040608568181800485476293972371375361312283852121110728525390625)
def q11EdgeS003G037082P04LogP6 : Rat := ((15868454834595136610080418529348588199361000912081377721829613816269242181626314582609145750904506118785380594697689409898409921 : Rat) / 943278988667442111348840352615776643452471676485514008454516897725800377271050324376519899808012651055715054580348515888833176152587890625)
theorem q11EdgeS003G037082P04LogH6_exact : hsum (q11EdgeS003G037082P04LogY ^ 2) 6 0 = q11EdgeS003G037082P04LogH6 := by
  have hBridge1 : q11EdgeS003G037082P04LogY = N3.frac (39814801361) (314692708305) := rfl
  have hInt2 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39814801361 : Int) * (39814801361 : Int) * (99031500660335815973025 : Int) = (1585218407415887452321 : Int) * 314692708305 * 314692708305 := rfl
  have hBridge6 : (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) = N3.frac (1585218407415887452321) (99031500660335815973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P04LogY ^ 2) = (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) := pow_two q11EdgeS003G037082P04LogY
  have hBridge8 : (q11EdgeS003G037082P04LogY ^ 2) = N3.frac (1585218407415887452321) (99031500660335815973025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G037082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G037082P04LogH5_exact : hsum (q11EdgeS003G037082P04LogY ^ 2) 5 1 = q11EdgeS003G037082P04LogH5 := by
  have hBridge1 : q11EdgeS003G037082P04LogY = N3.frac (39814801361) (314692708305) := rfl
  have hInt2 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39814801361 : Int) * (39814801361 : Int) * (99031500660335815973025 : Int) = (1585218407415887452321 : Int) * 314692708305 * 314692708305 := rfl
  have hBridge6 : (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) = N3.frac (1585218407415887452321) (99031500660335815973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P04LogY ^ 2) = (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) := pow_two q11EdgeS003G037082P04LogY
  have hBridge8 : (q11EdgeS003G037082P04LogY ^ 2) = N3.frac (1585218407415887452321) (99031500660335815973025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1585218407415887452321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 99031500660335815973025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G037082P04LogY ^ 2) * q11EdgeS003G037082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082P04LogY ^ 2) * q11EdgeS003G037082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082P04LogY ^ 2) * q11EdgeS003G037082P04LogH6)) = q11EdgeS003G037082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P04LogY ^ 2) 5 0 q11EdgeS003G037082P04LogH6 q11EdgeS003G037082P04LogH5 q11EdgeS003G037082P04LogH6_exact hBridge32
theorem q11EdgeS003G037082P04LogH4_exact : hsum (q11EdgeS003G037082P04LogY ^ 2) 4 2 = q11EdgeS003G037082P04LogH4 := by
  have hBridge1 : q11EdgeS003G037082P04LogY = N3.frac (39814801361) (314692708305) := rfl
  have hInt2 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39814801361 : Int) * (39814801361 : Int) * (99031500660335815973025 : Int) = (1585218407415887452321 : Int) * 314692708305 * 314692708305 := rfl
  have hBridge6 : (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) = N3.frac (1585218407415887452321) (99031500660335815973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P04LogY ^ 2) = (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) := pow_two q11EdgeS003G037082P04LogY
  have hBridge8 : (q11EdgeS003G037082P04LogY ^ 2) = N3.frac (1585218407415887452321) (99031500660335815973025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P04LogH4 = N3.frac (13624857690499221762644) (121038500807077108411475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1089346507263693975703275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1585218407415887452321 : Int) * (1 : Int) * (1089346507263693975703275 : Int) = (1585218407415887452321 : Int) * 99031500660335815973025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G037082P04LogY ^ 2) * q11EdgeS003G037082P04LogH5) = N3.frac (1585218407415887452321) (1089346507263693975703275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1089346507263693975703275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (121038500807077108411475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1089346507263693975703275 + (1585218407415887452321 : Int) * 9) * (121038500807077108411475 : Int) = (13624857690499221762644 : Int) * 9 * 1089346507263693975703275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082P04LogY ^ 2) * q11EdgeS003G037082P04LogH5)) = N3.frac (13624857690499221762644) (121038500807077108411475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121038500807077108411475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121038500807077108411475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13624857690499221762644 : Int) * 121038500807077108411475 = (13624857690499221762644 : Int) * 121038500807077108411475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082P04LogY ^ 2) * q11EdgeS003G037082P04LogH5)) = q11EdgeS003G037082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P04LogY ^ 2) 4 1 q11EdgeS003G037082P04LogH5 q11EdgeS003G037082P04LogH4 q11EdgeS003G037082P04LogH5_exact hBridge32
theorem q11EdgeS003G037082P04LogH3_exact : hsum (q11EdgeS003G037082P04LogY ^ 2) 3 3 = q11EdgeS003G037082P04LogH3 := by
  have hBridge1 : q11EdgeS003G037082P04LogY = N3.frac (39814801361) (314692708305) := rfl
  have hInt2 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39814801361 : Int) * (39814801361 : Int) * (99031500660335815973025 : Int) = (1585218407415887452321 : Int) * 314692708305 * 314692708305 := rfl
  have hBridge6 : (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) = N3.frac (1585218407415887452321) (99031500660335815973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P04LogY ^ 2) = (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) := pow_two q11EdgeS003G037082P04LogY
  have hBridge8 : (q11EdgeS003G037082P04LogY ^ 2) = N3.frac (1585218407415887452321) (99031500660335815973025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P04LogH3 = N3.frac (12137812999067922835217086974416153374102738943) (83906370608214796993707257027286320224403233125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P04LogH4 = N3.frac (13624857690499221762644) (121038500807077108411475) := rfl
  have hInt19 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (121038500807077108411475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11986624372602113856243893861040902889200461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1585218407415887452321 : Int) * (13624857690499221762644 : Int) * (11986624372602113856243893861040902889200461875 : Int) = (21598375209401282710456159053607212128896724 : Int) * 99031500660335815973025 * 121038500807077108411475 := rfl
  have hBridge23 : ((q11EdgeS003G037082P04LogY ^ 2) * q11EdgeS003G037082P04LogH4) = N3.frac (21598375209401282710456159053607212128896724) (11986624372602113856243893861040902889200461875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11986624372602113856243893861040902889200461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83906370608214796993707257027286320224403233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11986624372602113856243893861040902889200461875 + (21598375209401282710456159053607212128896724 : Int) * 7) * (83906370608214796993707257027286320224403233125 : Int) = (12137812999067922835217086974416153374102738943 : Int) * 7 * 11986624372602113856243893861040902889200461875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082P04LogY ^ 2) * q11EdgeS003G037082P04LogH4)) = N3.frac (12137812999067922835217086974416153374102738943) (83906370608214796993707257027286320224403233125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83906370608214796993707257027286320224403233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83906370608214796993707257027286320224403233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12137812999067922835217086974416153374102738943 : Int) * 83906370608214796993707257027286320224403233125 = (12137812999067922835217086974416153374102738943 : Int) * 83906370608214796993707257027286320224403233125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082P04LogY ^ 2) * q11EdgeS003G037082P04LogH4)) = q11EdgeS003G037082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P04LogY ^ 2) 3 2 q11EdgeS003G037082P04LogH4 q11EdgeS003G037082P04LogH3 q11EdgeS003G037082P04LogH4_exact hBridge32
theorem q11EdgeS003G037082P04LogH2_exact : hsum (q11EdgeS003G037082P04LogY ^ 2) 2 4 = q11EdgeS003G037082P04LogH2 := by
  have hBridge1 : q11EdgeS003G037082P04LogY = N3.frac (39814801361) (314692708305) := rfl
  have hInt2 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39814801361 : Int) * (39814801361 : Int) * (99031500660335815973025 : Int) = (1585218407415887452321 : Int) * 314692708305 * 314692708305 := rfl
  have hBridge6 : (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) = N3.frac (1585218407415887452321) (99031500660335815973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P04LogY ^ 2) = (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) := pow_two q11EdgeS003G037082P04LogY
  have hBridge8 : (q11EdgeS003G037082P04LogY ^ 2) = N3.frac (1585218407415887452321) (99031500660335815973025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P04LogH2 = N3.frac (1681115843850655383125148859539364179132036237799943914035677979727328) (8309373796293805369392880153255139506632582053926001070581827786453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P04LogH3 = N3.frac (12137812999067922835217086974416153374102738943) (83906370608214796993707257027286320224403233125) := rfl
  have hInt19 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83906370608214796993707257027286320224403233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8309373796293805369392880153255139506632582053926001070581827786453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1585218407415887452321 : Int) * (12137812999067922835217086974416153374102738943 : Int) * (8309373796293805369392880153255139506632582053926001070581827786453125 : Int) = (19241084591894309246572828888336277805519827014743699919312422436703 : Int) * 99031500660335815973025 * 83906370608214796993707257027286320224403233125 := rfl
  have hBridge23 : ((q11EdgeS003G037082P04LogY ^ 2) * q11EdgeS003G037082P04LogH3) = N3.frac (19241084591894309246572828888336277805519827014743699919312422436703) (8309373796293805369392880153255139506632582053926001070581827786453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8309373796293805369392880153255139506632582053926001070581827786453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8309373796293805369392880153255139506632582053926001070581827786453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8309373796293805369392880153255139506632582053926001070581827786453125 + (19241084591894309246572828888336277805519827014743699919312422436703 : Int) * 5) * (8309373796293805369392880153255139506632582053926001070581827786453125 : Int) = (1681115843850655383125148859539364179132036237799943914035677979727328 : Int) * 5 * 8309373796293805369392880153255139506632582053926001070581827786453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082P04LogY ^ 2) * q11EdgeS003G037082P04LogH3)) = N3.frac (1681115843850655383125148859539364179132036237799943914035677979727328) (8309373796293805369392880153255139506632582053926001070581827786453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8309373796293805369392880153255139506632582053926001070581827786453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8309373796293805369392880153255139506632582053926001070581827786453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1681115843850655383125148859539364179132036237799943914035677979727328 : Int) * 8309373796293805369392880153255139506632582053926001070581827786453125 = (1681115843850655383125148859539364179132036237799943914035677979727328 : Int) * 8309373796293805369392880153255139506632582053926001070581827786453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082P04LogY ^ 2) * q11EdgeS003G037082P04LogH3)) = q11EdgeS003G037082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P04LogY ^ 2) 2 3 q11EdgeS003G037082P04LogH3 q11EdgeS003G037082P04LogH2 q11EdgeS003G037082P04LogH3_exact hBridge32
theorem q11EdgeS003G037082P04LogH1_exact : hsum (q11EdgeS003G037082P04LogY ^ 2) 1 5 = q11EdgeS003G037082P04LogH1 := by
  have hBridge1 : q11EdgeS003G037082P04LogY = N3.frac (39814801361) (314692708305) := rfl
  have hInt2 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39814801361 : Int) * (39814801361 : Int) * (99031500660335815973025 : Int) = (1585218407415887452321 : Int) * 314692708305 * 314692708305 := rfl
  have hBridge6 : (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) = N3.frac (1585218407415887452321) (99031500660335815973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P04LogY ^ 2) = (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) := pow_two q11EdgeS003G037082P04LogY
  have hBridge8 : (q11EdgeS003G037082P04LogY ^ 2) = N3.frac (1585218407415887452321) (99031500660335815973025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P04LogH1 = N3.frac (276961521312219589137556939306880882906017323922082553498806083477007858900864334089989712663) (822889756594647112439573397085289888801649209845378869596092298089003615697553238085426953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P04LogH2 = N3.frac (1681115843850655383125148859539364179132036237799943914035677979727328) (8309373796293805369392880153255139506632582053926001070581827786453125) := rfl
  have hInt19 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8309373796293805369392880153255139506632582053926001070581827786453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (822889756594647112439573397085289888801649209845378869596092298089003615697553238085426953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1585218407415887452321 : Int) * (1681115843850655383125148859539364179132036237799943914035677979727328 : Int) * (822889756594647112439573397085289888801649209845378869596092298089003615697553238085426953125 : Int) = (2664935780670551657699140278450919972134253973622930300108650780673320335013254728180728288 : Int) * 99031500660335815973025 * 8309373796293805369392880153255139506632582053926001070581827786453125 := rfl
  have hBridge23 : ((q11EdgeS003G037082P04LogY ^ 2) * q11EdgeS003G037082P04LogH2) = N3.frac (2664935780670551657699140278450919972134253973622930300108650780673320335013254728180728288) (822889756594647112439573397085289888801649209845378869596092298089003615697553238085426953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (822889756594647112439573397085289888801649209845378869596092298089003615697553238085426953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (822889756594647112439573397085289888801649209845378869596092298089003615697553238085426953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 822889756594647112439573397085289888801649209845378869596092298089003615697553238085426953125 + (2664935780670551657699140278450919972134253973622930300108650780673320335013254728180728288 : Int) * 3) * (822889756594647112439573397085289888801649209845378869596092298089003615697553238085426953125 : Int) = (276961521312219589137556939306880882906017323922082553498806083477007858900864334089989712663 : Int) * 3 * 822889756594647112439573397085289888801649209845378869596092298089003615697553238085426953125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082P04LogY ^ 2) * q11EdgeS003G037082P04LogH2)) = N3.frac (276961521312219589137556939306880882906017323922082553498806083477007858900864334089989712663) (822889756594647112439573397085289888801649209845378869596092298089003615697553238085426953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (822889756594647112439573397085289888801649209845378869596092298089003615697553238085426953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (822889756594647112439573397085289888801649209845378869596092298089003615697553238085426953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (276961521312219589137556939306880882906017323922082553498806083477007858900864334089989712663 : Int) * 822889756594647112439573397085289888801649209845378869596092298089003615697553238085426953125 = (276961521312219589137556939306880882906017323922082553498806083477007858900864334089989712663 : Int) * 822889756594647112439573397085289888801649209845378869596092298089003615697553238085426953125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082P04LogY ^ 2) * q11EdgeS003G037082P04LogH2)) = q11EdgeS003G037082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P04LogY ^ 2) 1 4 q11EdgeS003G037082P04LogH2 q11EdgeS003G037082P04LogH1 q11EdgeS003G037082P04LogH2_exact hBridge32
theorem q11EdgeS003G037082P04LogH0_exact : hsum (q11EdgeS003G037082P04LogY ^ 2) 0 6 = q11EdgeS003G037082P04LogH0 := by
  have hBridge1 : q11EdgeS003G037082P04LogY = N3.frac (39814801361) (314692708305) := rfl
  have hInt2 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39814801361 : Int) * (39814801361 : Int) * (99031500660335815973025 : Int) = (1585218407415887452321 : Int) * 314692708305 * 314692708305 := rfl
  have hBridge6 : (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) = N3.frac (1585218407415887452321) (99031500660335815973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P04LogY ^ 2) = (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) := pow_two q11EdgeS003G037082P04LogY
  have hBridge8 : (q11EdgeS003G037082P04LogY ^ 2) = N3.frac (1585218407415887452321) (99031500660335815973025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P04LogH0 = N3.frac (81931051975316412500546163779072706939455395083732205264290931443253856696500874737527938247703192302225746841893948) (81492007473586374392329843914140729621009951656813235902984416666515264630515096955100313449539623702836232939453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P04LogH1 = N3.frac (276961521312219589137556939306880882906017323922082553498806083477007858900864334089989712663) (822889756594647112439573397085289888801649209845378869596092298089003615697553238085426953125) := rfl
  have hInt19 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (822889756594647112439573397085289888801649209845378869596092298089003615697553238085426953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (81492007473586374392329843914140729621009951656813235902984416666515264630515096955100313449539623702836232939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1585218407415887452321 : Int) * (276961521312219589137556939306880882906017323922082553498806083477007858900864334089989712663 : Int) * (81492007473586374392329843914140729621009951656813235902984416666515264630515096955100313449539623702836232939453125 : Int) = (439044501730038108216319864931977318445443426918969361306514776738592065985777782427624798163568599389513902440823 : Int) * 99031500660335815973025 * 822889756594647112439573397085289888801649209845378869596092298089003615697553238085426953125 := rfl
  have hBridge23 : ((q11EdgeS003G037082P04LogY ^ 2) * q11EdgeS003G037082P04LogH1) = N3.frac (439044501730038108216319864931977318445443426918969361306514776738592065985777782427624798163568599389513902440823) (81492007473586374392329843914140729621009951656813235902984416666515264630515096955100313449539623702836232939453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81492007473586374392329843914140729621009951656813235902984416666515264630515096955100313449539623702836232939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (81492007473586374392329843914140729621009951656813235902984416666515264630515096955100313449539623702836232939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 81492007473586374392329843914140729621009951656813235902984416666515264630515096955100313449539623702836232939453125 + (439044501730038108216319864931977318445443426918969361306514776738592065985777782427624798163568599389513902440823 : Int) * 1) * (81492007473586374392329843914140729621009951656813235902984416666515264630515096955100313449539623702836232939453125 : Int) = (81931051975316412500546163779072706939455395083732205264290931443253856696500874737527938247703192302225746841893948 : Int) * 1 * 81492007473586374392329843914140729621009951656813235902984416666515264630515096955100313449539623702836232939453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082P04LogY ^ 2) * q11EdgeS003G037082P04LogH1)) = N3.frac (81931051975316412500546163779072706939455395083732205264290931443253856696500874737527938247703192302225746841893948) (81492007473586374392329843914140729621009951656813235902984416666515264630515096955100313449539623702836232939453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81492007473586374392329843914140729621009951656813235902984416666515264630515096955100313449539623702836232939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81492007473586374392329843914140729621009951656813235902984416666515264630515096955100313449539623702836232939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81931051975316412500546163779072706939455395083732205264290931443253856696500874737527938247703192302225746841893948 : Int) * 81492007473586374392329843914140729621009951656813235902984416666515264630515096955100313449539623702836232939453125 = (81931051975316412500546163779072706939455395083732205264290931443253856696500874737527938247703192302225746841893948 : Int) * 81492007473586374392329843914140729621009951656813235902984416666515264630515096955100313449539623702836232939453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082P04LogY ^ 2) * q11EdgeS003G037082P04LogH1)) = q11EdgeS003G037082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P04LogY ^ 2) 0 5 q11EdgeS003G037082P04LogH1 q11EdgeS003G037082P04LogH0 q11EdgeS003G037082P04LogH1_exact hBridge32
theorem q11EdgeS003G037082P04LogP0_exact : (q11EdgeS003G037082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G037082P04LogP0 := by
  have hBridge1 : q11EdgeS003G037082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G037082P04LogP1_exact : (q11EdgeS003G037082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G037082P04LogP1 := by
  have hBridge1 : q11EdgeS003G037082P04LogP1 = N3.frac (1585218407415887452321) (99031500660335815973025) := rfl
  have hBridge2 : q11EdgeS003G037082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082P04LogY = N3.frac (39814801361) (314692708305) := rfl
  have hInt4 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39814801361 : Int) * (39814801361 : Int) * (99031500660335815973025 : Int) = (1585218407415887452321 : Int) * 314692708305 * 314692708305 := rfl
  have hBridge8 : (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) = N3.frac (1585218407415887452321) (99031500660335815973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P04LogY ^ 2) = (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) := pow_two q11EdgeS003G037082P04LogY
  have hBridge10 : (q11EdgeS003G037082P04LogY ^ 2) = N3.frac (1585218407415887452321) (99031500660335815973025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1585218407415887452321 : Int) * (99031500660335815973025 : Int) = (1585218407415887452321 : Int) * 1 * 99031500660335815973025 := rfl
  have hBridge15 : (q11EdgeS003G037082P04LogP0 * (q11EdgeS003G037082P04LogY ^ 2)) = N3.frac (1585218407415887452321) (99031500660335815973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1585218407415887452321 : Int) * 99031500660335815973025 = (1585218407415887452321 : Int) * 99031500660335815973025 := rfl
  have hBridge19 : (q11EdgeS003G037082P04LogP0 * (q11EdgeS003G037082P04LogY ^ 2)) = q11EdgeS003G037082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P04LogY ^ 2) 0 q11EdgeS003G037082P04LogP0 q11EdgeS003G037082P04LogP1 q11EdgeS003G037082P04LogP0_exact hBridge19
theorem q11EdgeS003G037082P04LogP2_exact : (q11EdgeS003G037082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G037082P04LogP2 := by
  have hBridge1 : q11EdgeS003G037082P04LogP2 = N3.frac (2512917399210162538492130518292052048287041) (9807238123038093155108640431760738727527650625) := rfl
  have hBridge2 : q11EdgeS003G037082P04LogP1 = N3.frac (1585218407415887452321) (99031500660335815973025) := rfl
  have hBridge3 : q11EdgeS003G037082P04LogY = N3.frac (39814801361) (314692708305) := rfl
  have hInt4 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39814801361 : Int) * (39814801361 : Int) * (99031500660335815973025 : Int) = (1585218407415887452321 : Int) * 314692708305 * 314692708305 := rfl
  have hBridge8 : (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) = N3.frac (1585218407415887452321) (99031500660335815973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P04LogY ^ 2) = (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) := pow_two q11EdgeS003G037082P04LogY
  have hBridge10 : (q11EdgeS003G037082P04LogY ^ 2) = N3.frac (1585218407415887452321) (99031500660335815973025) := hBridge9.trans hBridge8
  have hInt11 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9807238123038093155108640431760738727527650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1585218407415887452321 : Int) * (1585218407415887452321 : Int) * (9807238123038093155108640431760738727527650625 : Int) = (2512917399210162538492130518292052048287041 : Int) * 99031500660335815973025 * 99031500660335815973025 := rfl
  have hBridge15 : (q11EdgeS003G037082P04LogP1 * (q11EdgeS003G037082P04LogY ^ 2)) = N3.frac (2512917399210162538492130518292052048287041) (9807238123038093155108640431760738727527650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9807238123038093155108640431760738727527650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9807238123038093155108640431760738727527650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2512917399210162538492130518292052048287041 : Int) * 9807238123038093155108640431760738727527650625 = (2512917399210162538492130518292052048287041 : Int) * 9807238123038093155108640431760738727527650625 := rfl
  have hBridge19 : (q11EdgeS003G037082P04LogP1 * (q11EdgeS003G037082P04LogY ^ 2)) = q11EdgeS003G037082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P04LogY ^ 2) 1 q11EdgeS003G037082P04LogP1 q11EdgeS003G037082P04LogP2 q11EdgeS003G037082P04LogP1_exact hBridge19
theorem q11EdgeS003G037082P04LogP3_exact : (q11EdgeS003G037082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G037082P04LogP3 := by
  have hBridge1 : q11EdgeS003G037082P04LogP3 = N3.frac (3983522917543607732530199118028817366906565027348914153609672161) (971225508657717510708258719211639682593418681627714410847226624390625) := rfl
  have hBridge2 : q11EdgeS003G037082P04LogP2 = N3.frac (2512917399210162538492130518292052048287041) (9807238123038093155108640431760738727527650625) := rfl
  have hBridge3 : q11EdgeS003G037082P04LogY = N3.frac (39814801361) (314692708305) := rfl
  have hInt4 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39814801361 : Int) * (39814801361 : Int) * (99031500660335815973025 : Int) = (1585218407415887452321 : Int) * 314692708305 * 314692708305 := rfl
  have hBridge8 : (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) = N3.frac (1585218407415887452321) (99031500660335815973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P04LogY ^ 2) = (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) := pow_two q11EdgeS003G037082P04LogY
  have hBridge10 : (q11EdgeS003G037082P04LogY ^ 2) = N3.frac (1585218407415887452321) (99031500660335815973025) := hBridge9.trans hBridge8
  have hInt11 : (9807238123038093155108640431760738727527650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (971225508657717510708258719211639682593418681627714410847226624390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2512917399210162538492130518292052048287041 : Int) * (1585218407415887452321 : Int) * (971225508657717510708258719211639682593418681627714410847226624390625 : Int) = (3983522917543607732530199118028817366906565027348914153609672161 : Int) * 9807238123038093155108640431760738727527650625 * 99031500660335815973025 := rfl
  have hBridge15 : (q11EdgeS003G037082P04LogP2 * (q11EdgeS003G037082P04LogY ^ 2)) = N3.frac (3983522917543607732530199118028817366906565027348914153609672161) (971225508657717510708258719211639682593418681627714410847226624390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (971225508657717510708258719211639682593418681627714410847226624390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (971225508657717510708258719211639682593418681627714410847226624390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3983522917543607732530199118028817366906565027348914153609672161 : Int) * 971225508657717510708258719211639682593418681627714410847226624390625 = (3983522917543607732530199118028817366906565027348914153609672161 : Int) * 971225508657717510708258719211639682593418681627714410847226624390625 := rfl
  have hBridge19 : (q11EdgeS003G037082P04LogP2 * (q11EdgeS003G037082P04LogY ^ 2)) = q11EdgeS003G037082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P04LogY ^ 2) 2 q11EdgeS003G037082P04LogP2 q11EdgeS003G037082P04LogP3 q11EdgeS003G037082P04LogP2_exact hBridge19
theorem q11EdgeS003G037082P04LogP4_exact : (q11EdgeS003G037082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G037082P04LogP4 := by
  have hBridge1 : q11EdgeS003G037082P04LogP4 = N3.frac (6314753855253167400233932300575426952853405564679327953838335398943132127902328535681) (96181919601971740415015072386592324665127829722187140602140658218195227808804923932062890625) := rfl
  have hBridge2 : q11EdgeS003G037082P04LogP3 = N3.frac (3983522917543607732530199118028817366906565027348914153609672161) (971225508657717510708258719211639682593418681627714410847226624390625) := rfl
  have hBridge3 : q11EdgeS003G037082P04LogY = N3.frac (39814801361) (314692708305) := rfl
  have hInt4 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39814801361 : Int) * (39814801361 : Int) * (99031500660335815973025 : Int) = (1585218407415887452321 : Int) * 314692708305 * 314692708305 := rfl
  have hBridge8 : (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) = N3.frac (1585218407415887452321) (99031500660335815973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P04LogY ^ 2) = (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) := pow_two q11EdgeS003G037082P04LogY
  have hBridge10 : (q11EdgeS003G037082P04LogY ^ 2) = N3.frac (1585218407415887452321) (99031500660335815973025) := hBridge9.trans hBridge8
  have hInt11 : (971225508657717510708258719211639682593418681627714410847226624390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96181919601971740415015072386592324665127829722187140602140658218195227808804923932062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3983522917543607732530199118028817366906565027348914153609672161 : Int) * (1585218407415887452321 : Int) * (96181919601971740415015072386592324665127829722187140602140658218195227808804923932062890625 : Int) = (6314753855253167400233932300575426952853405564679327953838335398943132127902328535681 : Int) * 971225508657717510708258719211639682593418681627714410847226624390625 * 99031500660335815973025 := rfl
  have hBridge15 : (q11EdgeS003G037082P04LogP3 * (q11EdgeS003G037082P04LogY ^ 2)) = N3.frac (6314753855253167400233932300575426952853405564679327953838335398943132127902328535681) (96181919601971740415015072386592324665127829722187140602140658218195227808804923932062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96181919601971740415015072386592324665127829722187140602140658218195227808804923932062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96181919601971740415015072386592324665127829722187140602140658218195227808804923932062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6314753855253167400233932300575426952853405564679327953838335398943132127902328535681 : Int) * 96181919601971740415015072386592324665127829722187140602140658218195227808804923932062890625 = (6314753855253167400233932300575426952853405564679327953838335398943132127902328535681 : Int) * 96181919601971740415015072386592324665127829722187140602140658218195227808804923932062890625 := rfl
  have hBridge19 : (q11EdgeS003G037082P04LogP3 * (q11EdgeS003G037082P04LogY ^ 2)) = q11EdgeS003G037082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P04LogY ^ 2) 3 q11EdgeS003G037082P04LogP3 q11EdgeS003G037082P04LogP4 q11EdgeS003G037082P04LogP3_exact hBridge19
theorem q11EdgeS003G037082P04LogP5_exact : (q11EdgeS003G037082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G037082P04LogP5 := by
  have hBridge1 : q11EdgeS003G037082P04LogP5 = N3.frac (10010264049647761500798618181413044541449044391484938746497225662700604597553817869556260412794909634765601) (9525039834575030773129462275678786579079085258588560040608568181800485476293972371375361312283852121110728525390625) := rfl
  have hBridge2 : q11EdgeS003G037082P04LogP4 = N3.frac (6314753855253167400233932300575426952853405564679327953838335398943132127902328535681) (96181919601971740415015072386592324665127829722187140602140658218195227808804923932062890625) := rfl
  have hBridge3 : q11EdgeS003G037082P04LogY = N3.frac (39814801361) (314692708305) := rfl
  have hInt4 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39814801361 : Int) * (39814801361 : Int) * (99031500660335815973025 : Int) = (1585218407415887452321 : Int) * 314692708305 * 314692708305 := rfl
  have hBridge8 : (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) = N3.frac (1585218407415887452321) (99031500660335815973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P04LogY ^ 2) = (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) := pow_two q11EdgeS003G037082P04LogY
  have hBridge10 : (q11EdgeS003G037082P04LogY ^ 2) = N3.frac (1585218407415887452321) (99031500660335815973025) := hBridge9.trans hBridge8
  have hInt11 : (96181919601971740415015072386592324665127829722187140602140658218195227808804923932062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9525039834575030773129462275678786579079085258588560040608568181800485476293972371375361312283852121110728525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6314753855253167400233932300575426952853405564679327953838335398943132127902328535681 : Int) * (1585218407415887452321 : Int) * (9525039834575030773129462275678786579079085258588560040608568181800485476293972371375361312283852121110728525390625 : Int) = (10010264049647761500798618181413044541449044391484938746497225662700604597553817869556260412794909634765601 : Int) * 96181919601971740415015072386592324665127829722187140602140658218195227808804923932062890625 * 99031500660335815973025 := rfl
  have hBridge15 : (q11EdgeS003G037082P04LogP4 * (q11EdgeS003G037082P04LogY ^ 2)) = N3.frac (10010264049647761500798618181413044541449044391484938746497225662700604597553817869556260412794909634765601) (9525039834575030773129462275678786579079085258588560040608568181800485476293972371375361312283852121110728525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9525039834575030773129462275678786579079085258588560040608568181800485476293972371375361312283852121110728525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9525039834575030773129462275678786579079085258588560040608568181800485476293972371375361312283852121110728525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10010264049647761500798618181413044541449044391484938746497225662700604597553817869556260412794909634765601 : Int) * 9525039834575030773129462275678786579079085258588560040608568181800485476293972371375361312283852121110728525390625 = (10010264049647761500798618181413044541449044391484938746497225662700604597553817869556260412794909634765601 : Int) * 9525039834575030773129462275678786579079085258588560040608568181800485476293972371375361312283852121110728525390625 := rfl
  have hBridge19 : (q11EdgeS003G037082P04LogP4 * (q11EdgeS003G037082P04LogY ^ 2)) = q11EdgeS003G037082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P04LogY ^ 2) 4 q11EdgeS003G037082P04LogP4 q11EdgeS003G037082P04LogP5 q11EdgeS003G037082P04LogP4_exact hBridge19
theorem q11EdgeS003G037082P04LogP6_exact : (q11EdgeS003G037082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G037082P04LogP6 := by
  have hBridge1 : q11EdgeS003G037082P04LogP6 = N3.frac (15868454834595136610080418529348588199361000912081377721829613816269242181626314582609145750904506118785380594697689409898409921) (943278988667442111348840352615776643452471676485514008454516897725800377271050324376519899808012651055715054580348515888833176152587890625) := rfl
  have hBridge2 : q11EdgeS003G037082P04LogP5 = N3.frac (10010264049647761500798618181413044541449044391484938746497225662700604597553817869556260412794909634765601) (9525039834575030773129462275678786579079085258588560040608568181800485476293972371375361312283852121110728525390625) := rfl
  have hBridge3 : q11EdgeS003G037082P04LogY = N3.frac (39814801361) (314692708305) := rfl
  have hInt4 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39814801361 : Int) * (39814801361 : Int) * (99031500660335815973025 : Int) = (1585218407415887452321 : Int) * 314692708305 * 314692708305 := rfl
  have hBridge8 : (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) = N3.frac (1585218407415887452321) (99031500660335815973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P04LogY ^ 2) = (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) := pow_two q11EdgeS003G037082P04LogY
  have hBridge10 : (q11EdgeS003G037082P04LogY ^ 2) = N3.frac (1585218407415887452321) (99031500660335815973025) := hBridge9.trans hBridge8
  have hInt11 : (9525039834575030773129462275678786579079085258588560040608568181800485476293972371375361312283852121110728525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (943278988667442111348840352615776643452471676485514008454516897725800377271050324376519899808012651055715054580348515888833176152587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10010264049647761500798618181413044541449044391484938746497225662700604597553817869556260412794909634765601 : Int) * (1585218407415887452321 : Int) * (943278988667442111348840352615776643452471676485514008454516897725800377271050324376519899808012651055715054580348515888833176152587890625 : Int) = (15868454834595136610080418529348588199361000912081377721829613816269242181626314582609145750904506118785380594697689409898409921 : Int) * 9525039834575030773129462275678786579079085258588560040608568181800485476293972371375361312283852121110728525390625 * 99031500660335815973025 := rfl
  have hBridge15 : (q11EdgeS003G037082P04LogP5 * (q11EdgeS003G037082P04LogY ^ 2)) = N3.frac (15868454834595136610080418529348588199361000912081377721829613816269242181626314582609145750904506118785380594697689409898409921) (943278988667442111348840352615776643452471676485514008454516897725800377271050324376519899808012651055715054580348515888833176152587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (943278988667442111348840352615776643452471676485514008454516897725800377271050324376519899808012651055715054580348515888833176152587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (943278988667442111348840352615776643452471676485514008454516897725800377271050324376519899808012651055715054580348515888833176152587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15868454834595136610080418529348588199361000912081377721829613816269242181626314582609145750904506118785380594697689409898409921 : Int) * 943278988667442111348840352615776643452471676485514008454516897725800377271050324376519899808012651055715054580348515888833176152587890625 = (15868454834595136610080418529348588199361000912081377721829613816269242181626314582609145750904506118785380594697689409898409921 : Int) * 943278988667442111348840352615776643452471676485514008454516897725800377271050324376519899808012651055715054580348515888833176152587890625 := rfl
  have hBridge19 : (q11EdgeS003G037082P04LogP5 * (q11EdgeS003G037082P04LogY ^ 2)) = q11EdgeS003G037082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P04LogY ^ 2) 5 q11EdgeS003G037082P04LogP5 q11EdgeS003G037082P04LogP6 q11EdgeS003G037082P04LogP5_exact hBridge19
def q11EdgeS003G037082P04LogPositive : QI := ⟨((260460474357 : Rat) / 274877906944), ((32557559295 : Rat) / 34359738368)⟩
theorem q11EdgeS003G037082P04LogPositive_exact : logPos q11EdgeS003G037082P04LogArgument q11EdgeS003G037082P04LogK = q11EdgeS003G037082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G037082P04LogArgument q11EdgeS003G037082P04LogK q11EdgeS003G037082P04LogDown q11EdgeS003G037082P04LogUp q11EdgeS003G037082P04LogY q11EdgeS003G037082P04LogH0 q11EdgeS003G037082P04LogP6 q11EdgeS003G037082P04LogPositive
    q11EdgeS003G037082P04LogDown_exact q11EdgeS003G037082P04LogUp_exact q11EdgeS003G037082P04LogY_exact q11EdgeS003G037082P04LogH0_exact q11EdgeS003G037082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P04LogDown = N3.frac (177253754833) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G037082P04LogUp = N3.frac (1418030038665) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G037082P04LogY = N3.frac (39814801361) (314692708305) := rfl
  have hBridge7 : q11EdgeS003G037082P04LogH0 = N3.frac (81931051975316412500546163779072706939455395083732205264290931443253856696500874737527938247703192302225746841893948) (81492007473586374392329843914140729621009951656813235902984416666515264630515096955100313449539623702836232939453125) := rfl
  have hBridge8 : q11EdgeS003G037082P04LogP6 = N3.frac (15868454834595136610080418529348588199361000912081377721829613816269242181626314582609145750904506118785380594697689409898409921) (943278988667442111348840352615776643452471676485514008454516897725800377271050324376519899808012651055715054580348515888833176152587890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (177253754833 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177253754832 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G037082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (314692708305 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314692708304 rfl
  have hInt15 : (0 : Int) * 314692708305 ≤ (39814801361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39814801361 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G037082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81492007473586374392329843914140729621009951656813235902984416666515264630515096955100313449539623702836232939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25644940537074196908867977200218868091344357916239679111881028312996268633200571007990176622390041138456106653600354991845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39814801361 : Int) * (81931051975316412500546163779072706939455395083732205264290931443253856696500874737527938247703192302225746841893948 : Int) * (25644940537074196908867977200218868091344357916239679111881028312996268633200571007990176622390041138456106653600354991845703125 : Int) = (3262068559694989638832382814874352915570982808778573715116221941926821347868341991437417873520177015998702388689880612648063228 : Int) * 314692708305 * 81492007473586374392329843914140729621009951656813235902984416666515264630515096955100313449539623702836232939453125 := rfl
  have hBridge21 : (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogH0) = N3.frac (3262068559694989638832382814874352915570982808778573715116221941926821347868341991437417873520177015998702388689880612648063228) (25644940537074196908867977200218868091344357916239679111881028312996268633200571007990176622390041138456106653600354991845703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (25644940537074196908867977200218868091344357916239679111881028312996268633200571007990176622390041138456106653600354991845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25644940537074196908867977200218868091344357916239679111881028312996268633200571007990176622390041138456106653600354991845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3262068559694989638832382814874352915570982808778573715116221941926821347868341991437417873520177015998702388689880612648063228 : Int) * (25644940537074196908867977200218868091344357916239679111881028312996268633200571007990176622390041138456106653600354991845703125 : Int) = (6524137119389979277664765629748705831141965617557147430232443883853642695736683982874835747040354031997404777379761225296126456 : Int) * 1 * 25644940537074196908867977200218868091344357916239679111881028312996268633200571007990176622390041138456106653600354991845703125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogH0)) = N3.frac (6524137119389979277664765629748705831141965617557147430232443883853642695736683982874835747040354031997404777379761225296126456) (25644940537074196908867977200218868091344357916239679111881028312996268633200571007990176622390041138456106653600354991845703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (943278988667442111348840352615776643452471676485514008454516897725800377271050324376519899808012651055715054580348515888833176152587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (296843019630958760997173947185729942999020657419530187420568589955718815997217591649995807821310750700425887974250769695844236509793023235328369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39814801361 : Int) * (15868454834595136610080418529348588199361000912081377721829613816269242181626314582609145750904506118785380594697689409898409921 : Int) * (296843019630958760997173947185729942999020657419530187420568589955718815997217591649995807821310750700425887974250769695844236509793023235328369140625 : Int) = (631799377145405474987010773981757787883346918444659879061856787582101027555453999037080763174160097199248998968672553700778498194366702481 : Int) * 314692708305 * 943278988667442111348840352615776643452471676485514008454516897725800377271050324376519899808012651055715054580348515888833176152587890625 := rfl
  have hBridge31 : (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogP6) = N3.frac (631799377145405474987010773981757787883346918444659879061856787582101027555453999037080763174160097199248998968672553700778498194366702481) (296843019630958760997173947185729942999020657419530187420568589955718815997217591649995807821310750700425887974250769695844236509793023235328369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (314692708305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (39814801361 : Int) * (39814801361 : Int) * (99031500660335815973025 : Int) = (1585218407415887452321 : Int) * 314692708305 * 314692708305 := rfl
  have hBridge36 : (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) = N3.frac (1585218407415887452321) (99031500660335815973025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G037082P04LogY ^ 2) = (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogY) := pow_two q11EdgeS003G037082P04LogY
  have hBridge38 : (q11EdgeS003G037082P04LogY ^ 2) = N3.frac (1585218407415887452321) (99031500660335815973025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 99031500660335815973025 - (1585218407415887452321 : Int) * 1) * (99031500660335815973025 : Int) = (97446282252919928520704 : Int) * 1 * 99031500660335815973025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G037082P04LogY ^ 2)) = N3.frac (97446282252919928520704) (99031500660335815973025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (296843019630958760997173947185729942999020657419530187420568589955718815997217591649995807821310750700425887974250769695844236509793023235328369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (99031500660335815973025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (292091389940463916495276465397239355528976580042040501494614208625759005239798011533300234557318757981903340364446923805814004458164374732800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (97446282252919928520704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (631799377145405474987010773981757787883346918444659879061856787582101027555453999037080763174160097199248998968672553700778498194366702481 : Int) * 99031500660335815973025 * (292091389940463916495276465397239355528976580042040501494614208625759005239798011533300234557318757981903340364446923805814004458164374732800000000000 : Int) = (631799377145405474987010773981757787883346918444659879061856787582101027555453999037080763174160097199248998968672553700778498194366702481 : Int) * 296843019630958760997173947185729942999020657419530187420568589955718815997217591649995807821310750700425887974250769695844236509793023235328369140625 * (97446282252919928520704 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogP6) / ((1 : Rat) - (q11EdgeS003G037082P04LogY ^ 2))) = N3.frac (631799377145405474987010773981757787883346918444659879061856787582101027555453999037080763174160097199248998968672553700778498194366702481) (292091389940463916495276465397239355528976580042040501494614208625759005239798011533300234557318757981903340364446923805814004458164374732800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (292091389940463916495276465397239355528976580042040501494614208625759005239798011533300234557318757981903340364446923805814004458164374732800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (146045694970231958247638232698619677764488290021020250747307104312879502619899005766650117278659378990951670182223461902907002229082187366400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (631799377145405474987010773981757787883346918444659879061856787582101027555453999037080763174160097199248998968672553700778498194366702481 : Int) * (146045694970231958247638232698619677764488290021020250747307104312879502619899005766650117278659378990951670182223461902907002229082187366400000000000 : Int) = (631799377145405474987010773981757787883346918444659879061856787582101027555453999037080763174160097199248998968672553700778498194366702481 : Int) * 1 * 292091389940463916495276465397239355528976580042040501494614208625759005239798011533300234557318757981903340364446923805814004458164374732800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogP6) / ((1 : Rat) - (q11EdgeS003G037082P04LogY ^ 2)))) = N3.frac (631799377145405474987010773981757787883346918444659879061856787582101027555453999037080763174160097199248998968672553700778498194366702481) (146045694970231958247638232698619677764488290021020250747307104312879502619899005766650117278659378990951670182223461902907002229082187366400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G037082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G037082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G037082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G037082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1418030038665 : Int) * 137438953472 - (177253754833 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS003G037082P04LogUp - q11EdgeS003G037082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1418030038664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (177253754833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1418030038664 : Int) = (1 : Int) * 1099511627776 * (177253754833 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G037082P04LogUp - q11EdgeS003G037082P04LogDown) / q11EdgeS003G037082P04LogDown) = N3.frac (1) (1418030038664) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (25644940537074196908867977200218868091344357916239679111881028312996268633200571007990176622390041138456106653600354991845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (146045694970231958247638232698619677764488290021020250747307104312879502619899005766650117278659378990951670182223461902907002229082187366400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11245518512707860785068143917793715187865598331618559307542647032091721701732223444032059030456772182303278604031206566523839171639328427212800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6524137119389979277664765629748705831141965617557147430232443883853642695736683982874835747040354031997404777379761225296126456 : Int) * 146045694970231958247638232698619677764488290021020250747307104312879502619899005766650117278659378990951670182223461902907002229082187366400000000000 - (631799377145405474987010773981757787883346918444659879061856787582101027555453999037080763174160097199248998968672553700778498194366702481 : Int) * 25644940537074196908867977200218868091344357916239679111881028312996268633200571007990176622390041138456106653600354991845703125) * (11245518512707860785068143917793715187865598331618559307542647032091721701732223444032059030456772182303278604031206566523839171639328427212800000000000 : Int) = (2860888082319076919483684175512669423952995853747726018403677404349667251668426793595788246835621741428531878560659460232484165309981439080576055561571 : Int) * 25644940537074196908867977200218868091344357916239679111881028312996268633200571007990176622390041138456106653600354991845703125 * 146045694970231958247638232698619677764488290021020250747307104312879502619899005766650117278659378990951670182223461902907002229082187366400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogP6) / ((1 : Rat) - (q11EdgeS003G037082P04LogY ^ 2))))) = N3.frac (2860888082319076919483684175512669423952995853747726018403677404349667251668426793595788246835621741428531878560659460232484165309981439080576055561571) (11245518512707860785068143917793715187865598331618559307542647032091721701732223444032059030456772182303278604031206566523839171639328427212800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G037082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (11245518512707860785068143917793715187865598331618559307542647032091721701732223444032059030456772182303278604031206566523839171639328427212800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (109819516725662702979181092947204249881499983707212493237721162422770719743478744570625576469304415842805455117492251626209366910540316672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2860888082319076919483684175512669423952995853747726018403677404349667251668426793595788246835621741428531878560659460232484165309981439080576055561571 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 11245518512707860785068143917793715187865598331618559307542647032091721701732223444032059030456772182303278604031206566523839171639328427212800000000000) * (109819516725662702979181092947204249881499983707212493237721162422770719743478744570625576469304415842805455117492251626209366910540316672000000000000000000000 : Int) = (104059448567746095016006435486217551832266543155949316207984463772081507860124359628488295260138478196984586661739400326989994866419445650071214480149670497099 : Int) * 11245518512707860785068143917793715187865598331618559307542647032091721701732223444032059030456772182303278604031206566523839171639328427212800000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogP6) / ((1 : Rat) - (q11EdgeS003G037082P04LogY ^ 2))))) + ((q11EdgeS003G037082P04LogK : Rat) * L2.lo)) = N3.frac (104059448567746095016006435486217551832266543155949316207984463772081507860124359628488295260138478196984586661739400326989994866419445650071214480149670497099) (109819516725662702979181092947204249881499983707212493237721162422770719743478744570625576469304415842805455117492251626209366910540316672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (25644940537074196908867977200218868091344357916239679111881028312996268633200571007990176622390041138456106653600354991845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (146045694970231958247638232698619677764488290021020250747307104312879502619899005766650117278659378990951670182223461902907002229082187366400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2249103702541572157013628783558743037573119666323711861508529406418344340346444688806411806091354436460655720806241313304767834327865685442560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6524137119389979277664765629748705831141965617557147430232443883853642695736683982874835747040354031997404777379761225296126456 : Int) * 146045694970231958247638232698619677764488290021020250747307104312879502619899005766650117278659378990951670182223461902907002229082187366400000000000 + (631799377145405474987010773981757787883346918444659879061856787582101027555453999037080763174160097199248998968672553700778498194366702481 : Int) * 25644940537074196908867977200218868091344357916239679111881028312996268633200571007990176622390041138456106653600354991845703125) * (2249103702541572157013628783558743037573119666323711861508529406418344340346444688806411806091354436460655720806241313304767834327865685442560000000000 : Int) = (572177616483274804712815323732133816629237310616352288768831005145038639391214070367865632537466435791470506705868761214731947715980265560501705548729 : Int) * 25644940537074196908867977200218868091344357916239679111881028312996268633200571007990176622390041138456106653600354991845703125 * 146045694970231958247638232698619677764488290021020250747307104312879502619899005766650117278659378990951670182223461902907002229082187366400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogP6) / ((1 : Rat) - (q11EdgeS003G037082P04LogY ^ 2))))) = N3.frac (572177616483274804712815323732133816629237310616352288768831005145038639391214070367865632537466435791470506705868761214731947715980265560501705548729) (2249103702541572157013628783558743037573119666323711861508529406418344340346444688806411806091354436460655720806241313304767834327865685442560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2249103702541572157013628783558743037573119666323711861508529406418344340346444688806411806091354436460655720806241313304767834327865685442560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1418030038664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2249103702541572157013628783558743037573119666323711861508529406418344340346444688806411806091354436460655720806241313304767834327865685442560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((572177616483274804712815323732133816629237310616352288768831005145038639391214070367865632537466435791470506705868761214731947715980265560501705548729 : Int) * 1418030038664 + (1 : Int) * 2249103702541572157013628783558743037573119666323711861508529406418344340346444688806411806091354436460655720806241313304767834327865685442560000000000) * (2249103702541572157013628783558743037573119666323711861508529406418344340346444688806411806091354436460655720806241313304767834327865685442560000000000 : Int) = (572177616484860880917985539990120169093412547644272540962941906203834751510933304335780262378411383102737483845727756853257249680933399599541705548729 : Int) * 2249103702541572157013628783558743037573119666323711861508529406418344340346444688806411806091354436460655720806241313304767834327865685442560000000000 * 1418030038664 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogP6) / ((1 : Rat) - (q11EdgeS003G037082P04LogY ^ 2))))) + ((q11EdgeS003G037082P04LogUp - q11EdgeS003G037082P04LogDown) / q11EdgeS003G037082P04LogDown)) = N3.frac (572177616484860880917985539990120169093412547644272540962941906203834751510933304335780262378411383102737483845727756853257249680933399599541705548729) (2249103702541572157013628783558743037573119666323711861508529406418344340346444688806411806091354436460655720806241313304767834327865685442560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G037082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2249103702541572157013628783558743037573119666323711861508529406418344340346444688806411806091354436460655720806241313304767834327865685442560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (109819516725662702979181092947204249881499983707212493237721162422770719743478744570625576469304415842805455117492251626209366910540316672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((572177616484860880917985539990120169093412547644272540962941906203834751510933304335780262378411383102737483845727756853257249680933399599541705548729 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2249103702541572157013628783558743037573119666323711861508529406418344340346444688806411806091354436460655720806241313304767834327865685442560000000000) * (109819516725662702979181092947204249881499983707212493237721162422770719743478744570625576469304415842805455117492251626209366910540316672000000000000000000000 : Int) = (104059448568773707175356914421282388573469033667584378723598699367795619824907390635472717005823706688480559315044440329100398789258476562997545645713277220021 : Int) * 2249103702541572157013628783558743037573119666323711861508529406418344340346444688806411806091354436460655720806241313304767834327865685442560000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogP6) / ((1 : Rat) - (q11EdgeS003G037082P04LogY ^ 2))))) + ((q11EdgeS003G037082P04LogUp - q11EdgeS003G037082P04LogDown) / q11EdgeS003G037082P04LogDown)) + ((q11EdgeS003G037082P04LogK : Rat) * L2.hi)) = N3.frac (104059448568773707175356914421282388573469033667584378723598699367795619824907390635472717005823706688480559315044440329100398789258476562997545645713277220021) (109819516725662702979181092947204249881499983707212493237721162422770719743478744570625576469304415842805455117492251626209366910540316672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (109819516725662702979181092947204249881499983707212493237721162422770719743478744570625576469304415842805455117492251626209366910540316672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1041841897428 : Int) * 109819516725662702979181092947204249881499983707212493237721162422770719743478744570625576469304415842805455117492251626209366910540316672000000000000000000000 ≤ (104059448567746095016006435486217551832266543155949316207984463772081507860124359628488295260138478196984586661739400326989994866419445650071214480149670497099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105048529955578398604486103949651004629035318821102608830619600486756504060880401911741928530429312954405845704890484778766513240901203774585848375364575821824 rfl
  have hInt114 : (104059448567746095016006435486217551832266543155949316207984463772081507860124359628488295260138478196984586661739400326989994866419445650071214480149670497099 : Int) * 1099511627776 < ((1041841897428 : Int)+1) * 109819516725662702979181092947204249881499983707212493237721162422770719743478744570625576469304415842805455117492251626209366910540316672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4770986770084304374694988997553245252464664886109884407101561936014215682598342658883647938875102888399609412601766847442853669639112897414151624635424178175 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogP6) / ((1 : Rat) - (q11EdgeS003G037082P04LogY ^ 2))))) + ((q11EdgeS003G037082P04LogK : Rat) * L2.lo))) = N3.frac (1041841897428) 1099511627776 := root129_rdn_cert (1041841897428 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (109819516725662702979181092947204249881499983707212493237721162422770719743478744570625576469304415842805455117492251626209366910540316672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1041841897440 : Int)-1) * 109819516725662702979181092947204249881499983707212493237721162422770719743478744570625576469304415842805455117492251626209366910540316672000000000000000000000 < (104059448568773707175356914421282388573469033667584378723598699367795619824907390635472717005823706688480559315044440329100398789258476562997545645713277220021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26905364023144058611831730949645846005598151860294779537271109369186596035136190307317670571310604067352078397680409356062259522971419803066432760829806903295 rfl
  have hInt118 : (104059448568773707175356914421282388573469033667584378723598699367795619824907390635472717005823706688480559315044440329100398789258476562997545645713277220021 : Int) * 1099511627776 ≤ (1041841897440 : Int) * 109819516725662702979181092947204249881499983707212493237721162422770719743478744570625576469304415842805455117492251626209366910540316672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82914152702518644367349361997558403875901831846917713700450053053584123708342554263307905897993811775453376719811842270147107387568896868933567239170193096704 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogP6) / ((1 : Rat) - (q11EdgeS003G037082P04LogY ^ 2))))) + ((q11EdgeS003G037082P04LogUp - q11EdgeS003G037082P04LogDown) / q11EdgeS003G037082P04LogDown)) + ((q11EdgeS003G037082P04LogK : Rat) * L2.hi))) = N3.frac (1041841897440) 1099511627776 := root129_rup_cert (1041841897440 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G037082P04LogPositive.lo = N3.frac (260460474357) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G037082P04LogPositive.hi = N3.frac (32557559295) (34359738368) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1041841897428 : Int) * 274877906944 = (260460474357 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogP6) / ((1 : Rat) - (q11EdgeS003G037082P04LogY ^ 2))))) + ((q11EdgeS003G037082P04LogK : Rat) * L2.lo))) = q11EdgeS003G037082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1041841897440 : Int) * 34359738368 = (32557559295 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082P04LogY * q11EdgeS003G037082P04LogP6) / ((1 : Rat) - (q11EdgeS003G037082P04LogY ^ 2))))) + ((q11EdgeS003G037082P04LogUp - q11EdgeS003G037082P04LogDown) / q11EdgeS003G037082P04LogDown)) + ((q11EdgeS003G037082P04LogK : Rat) * L2.hi))) = q11EdgeS003G037082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G037082P04LogValue : QI := ⟨((260460474357 : Rat) / 274877906944), ((32557559295 : Rat) / 34359738368)⟩
theorem q11EdgeS003G037082P04LogValue_exact : logI q11EdgeS003G037082P04LogArgument = q11EdgeS003G037082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G037082P04LogArgument q11EdgeS003G037082P04LogK q11EdgeS003G037082P04LogPositive q11EdgeS003G037082P04LogValue q11EdgeS003G037082P04LogK_exact q11EdgeS003G037082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P04LogArgument = N3.frac (71755367901470152224921191784638589527659001) (27818825840013550286627689322685000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27818825840013550286627689322685000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27818825840013550286627689322685000024999999 rfl
  have hInt7 : (0 : Int) * 27818825840013550286627689322685000025000000 < (71755367901470152224921191784638589527659001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71755367901470152224921191784638589527659000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G037082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082P04LogPositive.lo = N3.frac (260460474357) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G037082P04LogPositive.hi = N3.frac (32557559295) (34359738368) := rfl
  have hBridge11 : q11EdgeS003G037082P04LogValue.lo = N3.frac (260460474357) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G037082P04LogValue.hi = N3.frac (32557559295) (34359738368) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (260460474357 : Int) * 274877906944 = (260460474357 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G037082P04LogPositive.lo = q11EdgeS003G037082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32557559295 : Int) * 34359738368 = (32557559295 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS003G037082P04LogPositive.hi = q11EdgeS003G037082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G037082P04AtanMagnitude : Rat := ((8035025187465037298251 : Rat) / 2682114490150000000000)
def q11EdgeS003G037082P04AtanReduced : Rat := ((2682114490150000000000 : Rat) / 8035025187465037298251)
def q11EdgeS003G037082P04AtanRatio : Rat := ((2693432773134962701749 : Rat) / 34822215240010149193004)
def q11EdgeS003G037082P04AtanDown : Rat := ((1328830529 : Rat) / 17179869184)
def q11EdgeS003G037082P04AtanUp : Rat := ((85045153857 : Rat) / 1099511627776)
def q11EdgeS003G037082P04AtanIndex : Nat := 1
theorem q11EdgeS003G037082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G037082P04AtanArgument = q11EdgeS003G037082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G037082P04AtanArgument = N3.frac (8035025187465037298251) (2682114490150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (0 : Int) * 2682114490150000000000 ≤ (8035025187465037298251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8035025187465037298251 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G037082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G037082P04AtanMagnitude = N3.frac (8035025187465037298251) (2682114490150000000000) := rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8035025187465037298251 : Int) * 2682114490150000000000 = (8035025187465037298251 : Int) * 2682114490150000000000 := rfl
  have hBridge11 : q11EdgeS003G037082P04AtanArgument = q11EdgeS003G037082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G037082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G037082P04AtanMagnitude = q11EdgeS003G037082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G037082P04AtanMagnitude = N3.frac (8035025187465037298251) (2682114490150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (1 : Int) * 2682114490150000000000 < (8035025187465037298251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5352910697315037298250 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G037082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8035025187465037298251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8035025187465037298251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2682114490150000000000 * (8035025187465037298251 : Int) = (2682114490150000000000 : Int) * 1 * (8035025187465037298251 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G037082P04AtanMagnitude) = N3.frac (2682114490150000000000) (8035025187465037298251) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G037082P04AtanReduced = N3.frac (2682114490150000000000) (8035025187465037298251) := rfl
  have hInt14 : (8035025187465037298251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8035025187465037298251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2682114490150000000000 : Int) * 8035025187465037298251 = (2682114490150000000000 : Int) * 8035025187465037298251 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G037082P04AtanMagnitude) = q11EdgeS003G037082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G037082P04AtanIndex_exact : atIdx q11EdgeS003G037082P04AtanReduced = q11EdgeS003G037082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G037082P04AtanReduced = N3.frac (2682114490150000000000) (8035025187465037298251) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8035025187465037298251 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8035025187465037298250 rfl
  have hInt12 : (1 : Int) * 8035025187465037298251 ≤ (2682114490150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13421890733734962701749 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G037082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8035025187465037298251 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8035025187465037298250 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2682114490150000000000 : Int) * 8 < (3 : Int) * 8035025187465037298251 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2648159641195111894752 rfl
  have hBridge25 : q11EdgeS003G037082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G037082P04AtanIndex]
theorem q11EdgeS003G037082P04AtanRatio_exact : (q11EdgeS003G037082P04AtanReduced - (q11EdgeS003G037082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G037082P04AtanReduced * ((q11EdgeS003G037082P04AtanIndex : Rat) / 4)) = q11EdgeS003G037082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G037082P04AtanReduced = N3.frac (2682114490150000000000) (8035025187465037298251) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G037082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G037082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G037082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G037082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8035025187465037298251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32140100749860149193004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2682114490150000000000 : Int) * 4 - (1 : Int) * 8035025187465037298251) * (32140100749860149193004 : Int) = (2693432773134962701749 : Int) * 8035025187465037298251 * 4 := rfl
  have hBridge16 : (q11EdgeS003G037082P04AtanReduced - ((q11EdgeS003G037082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2693432773134962701749) (32140100749860149193004) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8035025187465037298251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8035025187465037298251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2682114490150000000000 : Int) * (1 : Int) * (8035025187465037298251 : Int) = (670528622537500000000 : Int) * 8035025187465037298251 * 4 := rfl
  have hBridge22 : (q11EdgeS003G037082P04AtanReduced * ((q11EdgeS003G037082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (670528622537500000000) (8035025187465037298251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8035025187465037298251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8035025187465037298251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8035025187465037298251 + (670528622537500000000 : Int) * 1) * (8035025187465037298251 : Int) = (8705553810002537298251 : Int) * 1 * 8035025187465037298251 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G037082P04AtanReduced * ((q11EdgeS003G037082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8705553810002537298251) (8035025187465037298251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32140100749860149193004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8035025187465037298251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34822215240010149193004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8705553810002537298251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2693432773134962701749 : Int) * 8035025187465037298251 * (34822215240010149193004 : Int) = (2693432773134962701749 : Int) * 32140100749860149193004 * (8705553810002537298251 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082P04AtanReduced - ((q11EdgeS003G037082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082P04AtanReduced * ((q11EdgeS003G037082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2693432773134962701749) (34822215240010149193004) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G037082P04AtanRatio = N3.frac (2693432773134962701749) (34822215240010149193004) := rfl
  have hInt35 : (34822215240010149193004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34822215240010149193004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2693432773134962701749 : Int) * 34822215240010149193004 = (2693432773134962701749 : Int) * 34822215240010149193004 := rfl
  have hBridge38 : ((q11EdgeS003G037082P04AtanReduced - ((q11EdgeS003G037082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082P04AtanReduced * ((q11EdgeS003G037082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G037082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G037082P04AtanDown_exact : rdn q11EdgeS003G037082P04AtanRatio = q11EdgeS003G037082P04AtanDown := by
  have hBridge1 : q11EdgeS003G037082P04AtanRatio = N3.frac (2693432773134962701749) (34822215240010149193004) := rfl
  have hInt2 : 0 < (34822215240010149193004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (85045153856 : Int) * 34822215240010149193004 ≤ (2693432773134962701749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1437457616550373356800 rfl
  have hInt4 : (2693432773134962701749 : Int) * 1099511627776 < ((85045153856 : Int)+1) * 34822215240010149193004 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33384757623459775836203 rfl
  have hBridge5 : (rdn q11EdgeS003G037082P04AtanRatio) = N3.frac (85045153856) 1099511627776 := root129_rdn_cert (85045153856 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082P04AtanDown = N3.frac (1328830529) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85045153856 : Int) * 17179869184 = (1328830529 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G037082P04AtanRatio) = q11EdgeS003G037082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G037082P04AtanUp_exact : rup q11EdgeS003G037082P04AtanRatio = q11EdgeS003G037082P04AtanUp := by
  have hBridge1 : q11EdgeS003G037082P04AtanRatio = N3.frac (2693432773134962701749) (34822215240010149193004) := rfl
  have hInt2 : 0 < (34822215240010149193004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((85045153857 : Int)-1) * 34822215240010149193004 < (2693432773134962701749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1437457616550373356799 rfl
  have hInt4 : (2693432773134962701749 : Int) * 1099511627776 ≤ (85045153857 : Int) * 34822215240010149193004 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33384757623459775836204 rfl
  have hBridge5 : (rup q11EdgeS003G037082P04AtanRatio) = N3.frac (85045153857) 1099511627776 := root129_rup_cert (85045153857 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082P04AtanUp = N3.frac (85045153857) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85045153857 : Int) * 1099511627776 = (85045153857 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G037082P04AtanRatio) = q11EdgeS003G037082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G037082P04AtanH0 : Rat := ((7745294093042747599194913687694116572450374989241344188638140645486524125286743784389781955977527779404613 : Rat) / (3465 * 2 ^ 340))
def q11EdgeS003G037082P04AtanH1 : Rat := ((8733447116212830763616029072789788608016037056639430226046087024077756314935032018747 : Rat) / (3465 * 2 ^ 272))
def q11EdgeS003G037082P04AtanH2 : Rat := ((17741939690229558132255247188022463439642725164231990615807174213 : Rat) / (3465 * 2 ^ 204))
def q11EdgeS003G037082P04AtanH3 : Rat := ((8584182699310915040658543641529124110368575 : Rat) / (693 * 2 ^ 136))
def q11EdgeS003G037082P04AtanH4 : Rat := ((3230734841799659305847 : Rat) / (99 * 2 ^ 68))
def q11EdgeS003G037082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082P04AtanP1 : Rat := ((1765790574802419841 : Rat) / (1 * 2 ^ 68))
def q11EdgeS003G037082P04AtanP2 : Rat := ((3118016354061060259900635069230465281 : Rat) / (1 * 2 ^ 136))
def q11EdgeS003G037082P04AtanP3 : Rat := ((5505763890080825014439607259901879294874995237136040321 : Rat) / (1 * 2 ^ 204))
def q11EdgeS003G037082P04AtanP4 : Rat := ((9722025984192227093903069477032158985368944757424500547564193023746408961 : Rat) / (1 * 2 ^ 272))
def q11EdgeS003G037082P04AtanP5 : Rat := ((17167061850870854150914848330336088910405984729913369562137042000128839813090836316806595201 : Rat) / (1 * 2 ^ 340))
def q11EdgeS003G037082P04AtanP6 : Rat := ((30313436013317938991827169157658386651788218289318797321825610007893856989465426196328782182848409122937783041 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS003G037082P04AtanH6_exact : hsum (-q11EdgeS003G037082P04AtanDown ^ 2) 6 0 = q11EdgeS003G037082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G037082P04AtanDown = N3.frac (1328830529) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1328830529 : Int) * (1328830529 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1765790574802419841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P04AtanDown ^ 2) = (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) := pow_two q11EdgeS003G037082P04AtanDown
  have hBridge8 : (q11EdgeS003G037082P04AtanDown ^ 2) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P04AtanDown ^ 2)) = N3.frac (-1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G037082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G037082P04AtanH5_exact : hsum (-q11EdgeS003G037082P04AtanDown ^ 2) 5 1 = q11EdgeS003G037082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G037082P04AtanDown = N3.frac (1328830529) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1328830529 : Int) * (1328830529 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1765790574802419841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P04AtanDown ^ 2) = (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) := pow_two q11EdgeS003G037082P04AtanDown
  have hBridge8 : (q11EdgeS003G037082P04AtanDown ^ 2) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P04AtanDown ^ 2)) = N3.frac (-1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1765790574802419841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P04AtanDown ^ 2)) * q11EdgeS003G037082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082P04AtanDown ^ 2)) * q11EdgeS003G037082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082P04AtanDown ^ 2)) * q11EdgeS003G037082P04AtanH6)) = q11EdgeS003G037082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P04AtanDown ^ 2) 5 0 q11EdgeS003G037082P04AtanH6 q11EdgeS003G037082P04AtanH5 q11EdgeS003G037082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c77c312bbee545b3 : q11EdgeS003G037082P04AtanH4 = N3.frac (3230734841799659305847) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS003G037082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P04AtanH4_exact : hsum (-q11EdgeS003G037082P04AtanDown ^ 2) 4 2 = q11EdgeS003G037082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G037082P04AtanDown = N3.frac (1328830529) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1328830529 : Int) * (1328830529 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1765790574802419841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P04AtanDown ^ 2) = (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) := pow_two q11EdgeS003G037082P04AtanDown
  have hBridge8 : (q11EdgeS003G037082P04AtanDown ^ 2) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P04AtanDown ^ 2)) = N3.frac (-1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P04AtanH4 = N3.frac (3230734841799659305847) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_c77c312bbee545b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1765790574802419841 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-1765790574802419841 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P04AtanDown ^ 2)) * q11EdgeS003G037082P04AtanH5) = N3.frac (-1765790574802419841) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-1765790574802419841 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3230734841799659305847 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082P04AtanDown ^ 2)) * q11EdgeS003G037082P04AtanH5)) = N3.frac (3230734841799659305847) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3230734841799659305847 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3230734841799659305847 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082P04AtanDown ^ 2)) * q11EdgeS003G037082P04AtanH5)) = q11EdgeS003G037082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P04AtanDown ^ 2) 4 1 q11EdgeS003G037082P04AtanH5 q11EdgeS003G037082P04AtanH4 q11EdgeS003G037082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f240046a11b68a36 : q11EdgeS003G037082P04AtanH3 = N3.frac (8584182699310915040658543641529124110368575) (((693 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS003G037082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P04AtanH3_exact : hsum (-q11EdgeS003G037082P04AtanDown ^ 2) 3 3 = q11EdgeS003G037082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G037082P04AtanDown = N3.frac (1328830529) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1328830529 : Int) * (1328830529 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1765790574802419841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P04AtanDown ^ 2) = (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) := pow_two q11EdgeS003G037082P04AtanDown
  have hBridge8 : (q11EdgeS003G037082P04AtanDown ^ 2) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P04AtanDown ^ 2)) = N3.frac (-1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P04AtanH3 = N3.frac (8584182699310915040658543641529124110368575) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_f240046a11b68a36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P04AtanH4 = N3.frac (3230734841799659305847) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_c77c312bbee545b3
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1765790574802419841 : Int) * (3230734841799659305847 : Int) * (((99 * 2 ^ 136 : Nat) : Int) : Int) = (-5704801133335625336746058460229920110327 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P04AtanDown ^ 2)) * q11EdgeS003G037082P04AtanH4) = N3.frac (-5704801133335625336746058460229920110327) (((99 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 136 : Nat) : Int) + (-5704801133335625336746058460229920110327 : Int) * 7) * (((693 * 2 ^ 136 : Nat) : Int) : Int) = (8584182699310915040658543641529124110368575 : Int) * 7 * ((99 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082P04AtanDown ^ 2)) * q11EdgeS003G037082P04AtanH4)) = N3.frac (8584182699310915040658543641529124110368575) (((693 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8584182699310915040658543641529124110368575 : Int) * ((693 * 2 ^ 136 : Nat) : Int) = (8584182699310915040658543641529124110368575 : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082P04AtanDown ^ 2)) * q11EdgeS003G037082P04AtanH4)) = q11EdgeS003G037082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P04AtanDown ^ 2) 3 2 q11EdgeS003G037082P04AtanH4 q11EdgeS003G037082P04AtanH3 q11EdgeS003G037082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0a87251b8dc7d3db : q11EdgeS003G037082P04AtanH2 = N3.frac (17741939690229558132255247188022463439642725164231990615807174213) (((3465 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS003G037082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P04AtanH2_exact : hsum (-q11EdgeS003G037082P04AtanDown ^ 2) 2 4 = q11EdgeS003G037082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G037082P04AtanDown = N3.frac (1328830529) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1328830529 : Int) * (1328830529 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1765790574802419841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P04AtanDown ^ 2) = (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) := pow_two q11EdgeS003G037082P04AtanDown
  have hBridge8 : (q11EdgeS003G037082P04AtanDown ^ 2) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P04AtanDown ^ 2)) = N3.frac (-1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P04AtanH2 = N3.frac (17741939690229558132255247188022463439642725164231990615807174213) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_0a87251b8dc7d3db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P04AtanH3 = N3.frac (8584182699310915040658543641529124110368575) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_f240046a11b68a36
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1765790574802419841 : Int) * (8584182699310915040658543641529124110368575 : Int) * (((693 * 2 ^ 204 : Nat) : Int) : Int) = (-15157868902825208590805698371269499424692326166323268402896575 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P04AtanDown ^ 2)) * q11EdgeS003G037082P04AtanH3) = N3.frac (-15157868902825208590805698371269499424692326166323268402896575) (((693 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 204 : Nat) : Int) + (-15157868902825208590805698371269499424692326166323268402896575 : Int) * 5) * (((3465 * 2 ^ 204 : Nat) : Int) : Int) = (17741939690229558132255247188022463439642725164231990615807174213 : Int) * 5 * ((693 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082P04AtanDown ^ 2)) * q11EdgeS003G037082P04AtanH3)) = N3.frac (17741939690229558132255247188022463439642725164231990615807174213) (((3465 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (17741939690229558132255247188022463439642725164231990615807174213 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) = (17741939690229558132255247188022463439642725164231990615807174213 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082P04AtanDown ^ 2)) * q11EdgeS003G037082P04AtanH3)) = q11EdgeS003G037082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P04AtanDown ^ 2) 2 3 q11EdgeS003G037082P04AtanH3 q11EdgeS003G037082P04AtanH2 q11EdgeS003G037082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dbca94ffcacac985 : q11EdgeS003G037082P04AtanH1 = N3.frac (8733447116212830763616029072789788608016037056639430226046087024077756314935032018747) (((3465 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS003G037082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P04AtanH1_exact : hsum (-q11EdgeS003G037082P04AtanDown ^ 2) 1 5 = q11EdgeS003G037082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G037082P04AtanDown = N3.frac (1328830529) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1328830529 : Int) * (1328830529 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1765790574802419841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P04AtanDown ^ 2) = (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) := pow_two q11EdgeS003G037082P04AtanDown
  have hBridge8 : (q11EdgeS003G037082P04AtanDown ^ 2) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P04AtanDown ^ 2)) = N3.frac (-1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P04AtanH1 = N3.frac (8733447116212830763616029072789788608016037056639430226046087024077756314935032018747) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_dbca94ffcacac985
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P04AtanH2 = N3.frac (17741939690229558132255247188022463439642725164231990615807174213) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_0a87251b8dc7d3db
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1765790574802419841 : Int) * (17741939690229558132255247188022463439642725164231990615807174213 : Int) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (-31328549883720318071386952136634584062009424240339879601738496423940753080654760133 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P04AtanDown ^ 2)) * q11EdgeS003G037082P04AtanH2) = N3.frac (-31328549883720318071386952136634584062009424240339879601738496423940753080654760133) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) + (-31328549883720318071386952136634584062009424240339879601738496423940753080654760133 : Int) * 3) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (8733447116212830763616029072789788608016037056639430226046087024077756314935032018747 : Int) * 3 * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082P04AtanDown ^ 2)) * q11EdgeS003G037082P04AtanH2)) = N3.frac (8733447116212830763616029072789788608016037056639430226046087024077756314935032018747) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8733447116212830763616029072789788608016037056639430226046087024077756314935032018747 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) = (8733447116212830763616029072789788608016037056639430226046087024077756314935032018747 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082P04AtanDown ^ 2)) * q11EdgeS003G037082P04AtanH2)) = q11EdgeS003G037082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P04AtanDown ^ 2) 1 4 q11EdgeS003G037082P04AtanH2 q11EdgeS003G037082P04AtanH1 q11EdgeS003G037082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_828bbea744e496ac : q11EdgeS003G037082P04AtanH0 = N3.frac (7745294093042747599194913687694116572450374989241344188638140645486524125286743784389781955977527779404613) (((3465 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS003G037082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P04AtanH0_exact : hsum (-q11EdgeS003G037082P04AtanDown ^ 2) 0 6 = q11EdgeS003G037082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G037082P04AtanDown = N3.frac (1328830529) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1328830529 : Int) * (1328830529 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1765790574802419841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P04AtanDown ^ 2) = (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) := pow_two q11EdgeS003G037082P04AtanDown
  have hBridge8 : (q11EdgeS003G037082P04AtanDown ^ 2) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P04AtanDown ^ 2)) = N3.frac (-1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P04AtanH0 = N3.frac (7745294093042747599194913687694116572450374989241344188638140645486524125286743784389781955977527779404613) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_828bbea744e496ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P04AtanH1 = N3.frac (8733447116212830763616029072789788608016037056639430226046087024077756314935032018747) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_dbca94ffcacac985
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1765790574802419841 : Int) * (8733447116212830763616029072789788608016037056639430226046087024077756314935032018747 : Int) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (-15421438603343990386623814475542851241126658676716449790321589353014708352513891354958558208590876759227 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P04AtanDown ^ 2)) * q11EdgeS003G037082P04AtanH1) = N3.frac (-15421438603343990386623814475542851241126658676716449790321589353014708352513891354958558208590876759227) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) + (-15421438603343990386623814475542851241126658676716449790321589353014708352513891354958558208590876759227 : Int) * 1) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (7745294093042747599194913687694116572450374989241344188638140645486524125286743784389781955977527779404613 : Int) * 1 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082P04AtanDown ^ 2)) * q11EdgeS003G037082P04AtanH1)) = N3.frac (7745294093042747599194913687694116572450374989241344188638140645486524125286743784389781955977527779404613) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7745294093042747599194913687694116572450374989241344188638140645486524125286743784389781955977527779404613 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) = (7745294093042747599194913687694116572450374989241344188638140645486524125286743784389781955977527779404613 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082P04AtanDown ^ 2)) * q11EdgeS003G037082P04AtanH1)) = q11EdgeS003G037082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P04AtanDown ^ 2) 0 5 q11EdgeS003G037082P04AtanH1 q11EdgeS003G037082P04AtanH0 q11EdgeS003G037082P04AtanH1_exact hBridge33
theorem q11EdgeS003G037082P04AtanP0_exact : (q11EdgeS003G037082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G037082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G037082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_86bc6a73745b4466 : q11EdgeS003G037082P04AtanP1 = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS003G037082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P04AtanP1_exact : (q11EdgeS003G037082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G037082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G037082P04AtanP1 = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_86bc6a73745b4466
  have hBridge2 : q11EdgeS003G037082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082P04AtanDown = N3.frac (1328830529) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1328830529 : Int) * (1328830529 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1765790574802419841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P04AtanDown ^ 2) = (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) := pow_two q11EdgeS003G037082P04AtanDown
  have hBridge10 : (q11EdgeS003G037082P04AtanDown ^ 2) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1765790574802419841 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1765790574802419841 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P04AtanP0 * (q11EdgeS003G037082P04AtanDown ^ 2)) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1765790574802419841 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (1765790574802419841 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P04AtanP0 * (q11EdgeS003G037082P04AtanDown ^ 2)) = q11EdgeS003G037082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P04AtanDown ^ 2) 0 q11EdgeS003G037082P04AtanP0 q11EdgeS003G037082P04AtanP1 q11EdgeS003G037082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a720bfd03ac955cd : q11EdgeS003G037082P04AtanP2 = N3.frac (3118016354061060259900635069230465281) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS003G037082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P04AtanP2_exact : (q11EdgeS003G037082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G037082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G037082P04AtanP2 = N3.frac (3118016354061060259900635069230465281) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_a720bfd03ac955cd
  have hBridge2 : q11EdgeS003G037082P04AtanP1 = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_86bc6a73745b4466
  have hBridge3 : q11EdgeS003G037082P04AtanDown = N3.frac (1328830529) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1328830529 : Int) * (1328830529 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1765790574802419841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P04AtanDown ^ 2) = (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) := pow_two q11EdgeS003G037082P04AtanDown
  have hBridge10 : (q11EdgeS003G037082P04AtanDown ^ 2) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1765790574802419841 : Int) * (1765790574802419841 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (3118016354061060259900635069230465281 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P04AtanP1 * (q11EdgeS003G037082P04AtanDown ^ 2)) = N3.frac (3118016354061060259900635069230465281) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3118016354061060259900635069230465281 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (3118016354061060259900635069230465281 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P04AtanP1 * (q11EdgeS003G037082P04AtanDown ^ 2)) = q11EdgeS003G037082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P04AtanDown ^ 2) 1 q11EdgeS003G037082P04AtanP1 q11EdgeS003G037082P04AtanP2 q11EdgeS003G037082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_91ccc830a4790c8d : q11EdgeS003G037082P04AtanP3 = N3.frac (5505763890080825014439607259901879294874995237136040321) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS003G037082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P04AtanP3_exact : (q11EdgeS003G037082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G037082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G037082P04AtanP3 = N3.frac (5505763890080825014439607259901879294874995237136040321) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_91ccc830a4790c8d
  have hBridge2 : q11EdgeS003G037082P04AtanP2 = N3.frac (3118016354061060259900635069230465281) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_a720bfd03ac955cd
  have hBridge3 : q11EdgeS003G037082P04AtanDown = N3.frac (1328830529) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1328830529 : Int) * (1328830529 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1765790574802419841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P04AtanDown ^ 2) = (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) := pow_two q11EdgeS003G037082P04AtanDown
  have hBridge10 : (q11EdgeS003G037082P04AtanDown ^ 2) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3118016354061060259900635069230465281 : Int) * (1765790574802419841 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (5505763890080825014439607259901879294874995237136040321 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P04AtanP2 * (q11EdgeS003G037082P04AtanDown ^ 2)) = N3.frac (5505763890080825014439607259901879294874995237136040321) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5505763890080825014439607259901879294874995237136040321 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (5505763890080825014439607259901879294874995237136040321 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P04AtanP2 * (q11EdgeS003G037082P04AtanDown ^ 2)) = q11EdgeS003G037082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P04AtanDown ^ 2) 2 q11EdgeS003G037082P04AtanP2 q11EdgeS003G037082P04AtanP3 q11EdgeS003G037082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_58c359941bb0911e : q11EdgeS003G037082P04AtanP4 = N3.frac (9722025984192227093903069477032158985368944757424500547564193023746408961) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS003G037082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P04AtanP4_exact : (q11EdgeS003G037082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G037082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G037082P04AtanP4 = N3.frac (9722025984192227093903069477032158985368944757424500547564193023746408961) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_58c359941bb0911e
  have hBridge2 : q11EdgeS003G037082P04AtanP3 = N3.frac (5505763890080825014439607259901879294874995237136040321) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_91ccc830a4790c8d
  have hBridge3 : q11EdgeS003G037082P04AtanDown = N3.frac (1328830529) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1328830529 : Int) * (1328830529 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1765790574802419841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P04AtanDown ^ 2) = (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) := pow_two q11EdgeS003G037082P04AtanDown
  have hBridge10 : (q11EdgeS003G037082P04AtanDown ^ 2) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5505763890080825014439607259901879294874995237136040321 : Int) * (1765790574802419841 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (9722025984192227093903069477032158985368944757424500547564193023746408961 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P04AtanP3 * (q11EdgeS003G037082P04AtanDown ^ 2)) = N3.frac (9722025984192227093903069477032158985368944757424500547564193023746408961) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9722025984192227093903069477032158985368944757424500547564193023746408961 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (9722025984192227093903069477032158985368944757424500547564193023746408961 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P04AtanP3 * (q11EdgeS003G037082P04AtanDown ^ 2)) = q11EdgeS003G037082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P04AtanDown ^ 2) 3 q11EdgeS003G037082P04AtanP3 q11EdgeS003G037082P04AtanP4 q11EdgeS003G037082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5f8533d4bfca5781 : q11EdgeS003G037082P04AtanP5 = N3.frac (17167061850870854150914848330336088910405984729913369562137042000128839813090836316806595201) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS003G037082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P04AtanP5_exact : (q11EdgeS003G037082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G037082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G037082P04AtanP5 = N3.frac (17167061850870854150914848330336088910405984729913369562137042000128839813090836316806595201) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_5f8533d4bfca5781
  have hBridge2 : q11EdgeS003G037082P04AtanP4 = N3.frac (9722025984192227093903069477032158985368944757424500547564193023746408961) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_58c359941bb0911e
  have hBridge3 : q11EdgeS003G037082P04AtanDown = N3.frac (1328830529) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1328830529 : Int) * (1328830529 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1765790574802419841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P04AtanDown ^ 2) = (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) := pow_two q11EdgeS003G037082P04AtanDown
  have hBridge10 : (q11EdgeS003G037082P04AtanDown ^ 2) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9722025984192227093903069477032158985368944757424500547564193023746408961 : Int) * (1765790574802419841 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (17167061850870854150914848330336088910405984729913369562137042000128839813090836316806595201 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P04AtanP4 * (q11EdgeS003G037082P04AtanDown ^ 2)) = N3.frac (17167061850870854150914848330336088910405984729913369562137042000128839813090836316806595201) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17167061850870854150914848330336088910405984729913369562137042000128839813090836316806595201 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (17167061850870854150914848330336088910405984729913369562137042000128839813090836316806595201 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P04AtanP4 * (q11EdgeS003G037082P04AtanDown ^ 2)) = q11EdgeS003G037082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P04AtanDown ^ 2) 4 q11EdgeS003G037082P04AtanP4 q11EdgeS003G037082P04AtanP5 q11EdgeS003G037082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f4c0ce566879a65d : q11EdgeS003G037082P04AtanP6 = N3.frac (30313436013317938991827169157658386651788218289318797321825610007893856989465426196328782182848409122937783041) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS003G037082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P04AtanP6_exact : (q11EdgeS003G037082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G037082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G037082P04AtanP6 = N3.frac (30313436013317938991827169157658386651788218289318797321825610007893856989465426196328782182848409122937783041) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_f4c0ce566879a65d
  have hBridge2 : q11EdgeS003G037082P04AtanP5 = N3.frac (17167061850870854150914848330336088910405984729913369562137042000128839813090836316806595201) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_5f8533d4bfca5781
  have hBridge3 : q11EdgeS003G037082P04AtanDown = N3.frac (1328830529) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1328830529 : Int) * (1328830529 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1765790574802419841 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P04AtanDown ^ 2) = (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanDown) := pow_two q11EdgeS003G037082P04AtanDown
  have hBridge10 : (q11EdgeS003G037082P04AtanDown ^ 2) = N3.frac (1765790574802419841) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17167061850870854150914848330336088910405984729913369562137042000128839813090836316806595201 : Int) * (1765790574802419841 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (30313436013317938991827169157658386651788218289318797321825610007893856989465426196328782182848409122937783041 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P04AtanP5 * (q11EdgeS003G037082P04AtanDown ^ 2)) = N3.frac (30313436013317938991827169157658386651788218289318797321825610007893856989465426196328782182848409122937783041) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30313436013317938991827169157658386651788218289318797321825610007893856989465426196328782182848409122937783041 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (30313436013317938991827169157658386651788218289318797321825610007893856989465426196328782182848409122937783041 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P04AtanP5 * (q11EdgeS003G037082P04AtanDown ^ 2)) = q11EdgeS003G037082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P04AtanDown ^ 2) 5 q11EdgeS003G037082P04AtanP5 q11EdgeS003G037082P04AtanP6 q11EdgeS003G037082P04AtanP5_exact hBridge19
def q11EdgeS003G037082P04AtanSeries : QI := ⟨((3037716325050034910035010397445019842457536391010211176671064616640843766127768497234318938555377112668047327351042559198310880184368467 : Rat) / (3465 * 2 ^ 442)), ((3037716325085846366440306393386147481951298721872333742896520282636322012562386971999083356782925333323899091876876175465936863724307117 : Rat) / (3465 * 2 ^ 442))⟩
def q11EdgeS003G037082P04AtanShifted : QI := ⟨((1209067809570388910153284179146343982688129116989902948440786228968566476969668372256590367145847288321181813278723944848163796215521800455621714173667 : Rat) / (330448150634765625 * 2 ^ 442)), ((1209067809573804156781473170841391487409871394081405668053950739178832771940130559584432413515741038468144540752548763206680708707569793121805714530589 : Rat) / (330448150634765625 * 2 ^ 442))⟩
def q11EdgeS003G037082P04AtanPositive : QI := ⟨((4685897940546841047362109532182126611624918207841409391299186558380577366215175853895367539254889945798583014986238955507691227682893676884195260030691 : Rat) / (330448150634765625 * 2 ^ 442)), ((4685897940550256294009062782646956584097518307487708566053771487470096013593774196978736270842647939663970569251374015346886774053811324582385892139293 : Rat) / (330448150634765625 * 2 ^ 442))⟩
def q11EdgeS003G037082P04AtanValue : QI := ⟨((1372875778205 : Rat) / 1099511627776), ((1372875778207 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_27980e75b44a9e45 : q11EdgeS003G037082P04AtanSeries.lo = N3.frac (3037716325050034910035010397445019842457536391010211176671064616640843766127768497234318938555377112668047327351042559198310880184368467) (((3465 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS003G037082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f56b9343850498ec : q11EdgeS003G037082P04AtanSeries.hi = N3.frac (3037716325085846366440306393386147481951298721872333742896520282636322012562386971999083356782925333323899091876876175465936863724307117) (((3465 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS003G037082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P04AtanSeries_exact : atser q11EdgeS003G037082P04AtanRatio = q11EdgeS003G037082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G037082P04AtanRatio q11EdgeS003G037082P04AtanDown q11EdgeS003G037082P04AtanUp q11EdgeS003G037082P04AtanH0 q11EdgeS003G037082P04AtanP6 q11EdgeS003G037082P04AtanSeries
    q11EdgeS003G037082P04AtanDown_exact q11EdgeS003G037082P04AtanUp_exact q11EdgeS003G037082P04AtanH0_exact q11EdgeS003G037082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P04AtanDown = N3.frac (1328830529) (17179869184) := rfl
  have hBridge5 : q11EdgeS003G037082P04AtanUp = N3.frac (85045153857) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G037082P04AtanH0 = N3.frac (7745294093042747599194913687694116572450374989241344188638140645486524125286743784389781955977527779404613) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_828bbea744e496ac
  have hBridge7 : q11EdgeS003G037082P04AtanP6 = N3.frac (30313436013317938991827169157658386651788218289318797321825610007893856989465426196328782182848409122937783041) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_f4c0ce566879a65d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt10 : (0 : Int) * 17179869184 ≤ (1328830529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1328830529 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G037082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1328830529 : Int) * (7745294093042747599194913687694116572450374989241344188638140645486524125286743784389781955977527779404613 : Int) * (((3465 * 2 ^ 374 : Nat) : Int) : Int) = (10292183246918569511851657129727913715156898623201944706859096223518259315776046019698135898756272951218427197830277 : Int) * 17179869184 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanH0) = N3.frac (10292183246918569511851657129727913715156898623201944706859096223518259315776046019698135898756272951218427197830277) (((3465 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1328830529 : Int) * (30313436013317938991827169157658386651788218289318797321825610007893856989465426196328782182848409122937783041 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (40281419213384927915699423868343678335782276905362972494805308592537288159161689719678033485960226221641840272459258689 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanP6) = N3.frac (40281419213384927915699423868343678335782276905362972494805308592537288159161689719678033485960226221641840272459258689) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (40281419213384927915699423868343678335782276905362972494805308592537288159161689719678033485960226221641840272459258689 : Int) * 1 * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (3098570708721917531976878759103359871983252069643305576523485276349022166089360747667541037381555863203218482496866053 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanP6) / (13 : Rat)) = N3.frac (3098570708721917531976878759103359871983252069643305576523485276349022166089360747667541037381555863203218482496866053) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((10292183246918569511851657129727913715156898623201944706859096223518259315776046019698135898756272951218427197830277 : Int) * ((1 * 2 ^ 442 : Nat) : Int) - (3098570708721917531976878759103359871983252069643305576523485276349022166089360747667541037381555863203218482496866053 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((3465 * 2 ^ 442 : Nat) : Int) : Int) = (3037716325050034910035010397445019842457536391010211176671064616640843766127768497234318938555377112668047327351042559198310880184368467 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((1 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanH0) - ((q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanP6) / (13 : Rat))) = N3.frac (3037716325050034910035010397445019842457536391010211176671064616640843766127768497234318938555377112668047327351042559198310880184368467) (((3465 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((10292183246918569511851657129727913715156898623201944706859096223518259315776046019698135898756272951218427197830277 : Int) * ((1 * 2 ^ 442 : Nat) : Int) + (3098570708721917531976878759103359871983252069643305576523485276349022166089360747667541037381555863203218482496866053 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((3465 * 2 ^ 442 : Nat) : Int) : Int) = (3037716325050056383130021840333516442227336977294124020607907244748489073880733595957929937825358448727436381533174557502394583466115757 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((1 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanH0) + ((q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanP6) / (13 : Rat))) = N3.frac (3037716325050056383130021840333516442227336977294124020607907244748489073880733595957929937825358448727436381533174557502394583466115757) (((3465 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((85045153857 : Int) * 17179869184 - (1328830529 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge43 : (q11EdgeS003G037082P04AtanUp - q11EdgeS003G037082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((3037716325050056383130021840333516442227336977294124020607907244748489073880733595957929937825358448727436381533174557502394583466115757 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 442 : Nat) : Int)) * (((3465 * 2 ^ 442 : Nat) : Int) : Int) = (3037716325085846366440306393386147481951298721872333742896520282636322012562386971999083356782925333323899091876876175465936863724307117 : Int) * ((3465 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanH0) + ((q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G037082P04AtanUp - q11EdgeS003G037082P04AtanDown)) = N3.frac (3037716325085846366440306393386147481951298721872333742896520282636322012562386971999083356782925333323899091876876175465936863724307117) (((3465 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G037082P04AtanSeries.lo = N3.frac (3037716325050034910035010397445019842457536391010211176671064616640843766127768497234318938555377112668047327351042559198310880184368467) (((3465 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_27980e75b44a9e45
  have hBridge52 : q11EdgeS003G037082P04AtanSeries.hi = N3.frac (3037716325085846366440306393386147481951298721872333742896520282636322012562386971999083356782925333323899091876876175465936863724307117) (((3465 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_f56b9343850498ec
  have hInt53 : (((3465 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (3037716325050034910035010397445019842457536391010211176671064616640843766127768497234318938555377112668047327351042559198310880184368467 : Int) * ((3465 * 2 ^ 442 : Nat) : Int) = (3037716325050034910035010397445019842457536391010211176671064616640843766127768497234318938555377112668047327351042559198310880184368467 : Int) * ((3465 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanH0) - ((q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanP6) / (13 : Rat))) = q11EdgeS003G037082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (3037716325085846366440306393386147481951298721872333742896520282636322012562386971999083356782925333323899091876876175465936863724307117 : Int) * ((3465 * 2 ^ 442 : Nat) : Int) = (3037716325085846366440306393386147481951298721872333742896520282636322012562386971999083356782925333323899091876876175465936863724307117 : Int) * ((3465 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanH0) + ((q11EdgeS003G037082P04AtanDown * q11EdgeS003G037082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G037082P04AtanUp - q11EdgeS003G037082P04AtanDown)) = q11EdgeS003G037082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fae7fe9064ab9fc1 : q11EdgeS003G037082P04AtanShifted.lo = N3.frac (1209067809570388910153284179146343982688129116989902948440786228968566476969668372256590367145847288321181813278723944848163796215521800455621714173667) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS003G037082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_380d34da4c6f3bc7 : q11EdgeS003G037082P04AtanShifted.hi = N3.frac (1209067809573804156781473170841391487409871394081405668053950739178832771940130559584432413515741038468144540752548763206680708707569793121805714530589) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS003G037082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P04AtanShifted_exact : atanS q11EdgeS003G037082P04AtanReduced = q11EdgeS003G037082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G037082P04AtanReduced q11EdgeS003G037082P04AtanRatio q11EdgeS003G037082P04AtanIndex q11EdgeS003G037082P04AtanSeries q11EdgeS003G037082P04AtanShifted
    q11EdgeS003G037082P04AtanIndex_exact q11EdgeS003G037082P04AtanRatio_exact q11EdgeS003G037082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G037082P04AtanSeries.lo = N3.frac (3037716325050034910035010397445019842457536391010211176671064616640843766127768497234318938555377112668047327351042559198310880184368467) (((3465 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_27980e75b44a9e45
  have hBridge9 : q11EdgeS003G037082P04AtanSeries.hi = N3.frac (3037716325085846366440306393386147481951298721872333742896520282636322012562386971999083356782925333323899091876876175465936863724307117) (((3465 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_f56b9343850498ec
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 442 : Nat) : Int) + (3037716325050034910035010397445019842457536391010211176671064616640843766127768497234318938555377112668047327351042559198310880184368467 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) = (1209067809570388910153284179146343982688129116989902948440786228968566476969668372256590367145847288321181813278723944848163796215521800455621714173667 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G037082P04AtanSeries.lo) = N3.frac (1209067809570388910153284179146343982688129116989902948440786228968566476969668372256590367145847288321181813278723944848163796215521800455621714173667) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 442 : Nat) : Int) + (3037716325085846366440306393386147481951298721872333742896520282636322012562386971999083356782925333323899091876876175465936863724307117 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) = (1209067809573804156781473170841391487409871394081405668053950739178832771940130559584432413515741038468144540752548763206680708707569793121805714530589 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G037082P04AtanSeries.hi) = N3.frac (1209067809573804156781473170841391487409871394081405668053950739178832771940130559584432413515741038468144540752548763206680708707569793121805714530589) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G037082P04AtanShifted.lo = N3.frac (1209067809570388910153284179146343982688129116989902948440786228968566476969668372256590367145847288321181813278723944848163796215521800455621714173667) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_fae7fe9064ab9fc1
  have hBridge21 : q11EdgeS003G037082P04AtanShifted.hi = N3.frac (1209067809573804156781473170841391487409871394081405668053950739178832771940130559584432413515741038468144540752548763206680708707569793121805714530589) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_380d34da4c6f3bc7
  have hInt22 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (1209067809570388910153284179146343982688129116989902948440786228968566476969668372256590367145847288321181813278723944848163796215521800455621714173667 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) = (1209067809570388910153284179146343982688129116989902948440786228968566476969668372256590367145847288321181813278723944848163796215521800455621714173667 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G037082P04AtanSeries.lo) = q11EdgeS003G037082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (1209067809573804156781473170841391487409871394081405668053950739178832771940130559584432413515741038468144540752548763206680708707569793121805714530589 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) = (1209067809573804156781473170841391487409871394081405668053950739178832771940130559584432413515741038468144540752548763206680708707569793121805714530589 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G037082P04AtanSeries.hi) = q11EdgeS003G037082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G037082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b4ca2ff621b49052 : q11EdgeS003G037082P04AtanPositive.lo = N3.frac (4685897940546841047362109532182126611624918207841409391299186558380577366215175853895367539254889945798583014986238955507691227682893676884195260030691) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS003G037082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ff8f5eec94277b8 : q11EdgeS003G037082P04AtanPositive.hi = N3.frac (4685897940550256294009062782646956584097518307487708566053771487470096013593774196978736270842647939663970569251374015346886774053811324582385892139293) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS003G037082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P04AtanPositive_exact : atanP q11EdgeS003G037082P04AtanMagnitude = q11EdgeS003G037082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G037082P04AtanMagnitude q11EdgeS003G037082P04AtanReduced q11EdgeS003G037082P04AtanShifted q11EdgeS003G037082P04AtanPositive
    q11EdgeS003G037082P04AtanReduced_exact q11EdgeS003G037082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P04AtanMagnitude = N3.frac (8035025187465037298251) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (1 : Int) * 2682114490150000000000 < (8035025187465037298251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5352910697315037298250 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G037082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G037082P04AtanShifted.lo = N3.frac (1209067809570388910153284179146343982688129116989902948440786228968566476969668372256590367145847288321181813278723944848163796215521800455621714173667) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_fae7fe9064ab9fc1
  have hBridge24 : q11EdgeS003G037082P04AtanShifted.hi = N3.frac (1209067809573804156781473170841391487409871394081405668053950739178832771940130559584432413515741038468144540752548763206680708707569793121805714530589) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_380d34da4c6f3bc7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) - (1209067809573804156781473170841391487409871394081405668053950739178832771940130559584432413515741038468144540752548763206680708707569793121805714530589 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) = (4685897940546841047362109532182126611624918207841409391299186558380577366215175853895367539254889945798583014986238955507691227682893676884195260030691 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082P04AtanShifted.hi) = N3.frac (4685897940546841047362109532182126611624918207841409391299186558380577366215175853895367539254889945798583014986238955507691227682893676884195260030691) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) - (1209067809570388910153284179146343982688129116989902948440786228968566476969668372256590367145847288321181813278723944848163796215521800455621714173667 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) = (4685897940550256294009062782646956584097518307487708566053771487470096013593774196978736270842647939663970569251374015346886774053811324582385892139293 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082P04AtanShifted.lo) = N3.frac (4685897940550256294009062782646956584097518307487708566053771487470096013593774196978736270842647939663970569251374015346886774053811324582385892139293) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G037082P04AtanPositive.lo = N3.frac (4685897940546841047362109532182126611624918207841409391299186558380577366215175853895367539254889945798583014986238955507691227682893676884195260030691) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_b4ca2ff621b49052
  have hBridge46 : q11EdgeS003G037082P04AtanPositive.hi = N3.frac (4685897940550256294009062782646956584097518307487708566053771487470096013593774196978736270842647939663970569251374015346886774053811324582385892139293) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_2ff8f5eec94277b8
  have hInt47 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (4685897940546841047362109532182126611624918207841409391299186558380577366215175853895367539254889945798583014986238955507691227682893676884195260030691 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) = (4685897940546841047362109532182126611624918207841409391299186558380577366215175853895367539254889945798583014986238955507691227682893676884195260030691 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082P04AtanShifted.hi) = q11EdgeS003G037082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (4685897940550256294009062782646956584097518307487708566053771487470096013593774196978736270842647939663970569251374015346886774053811324582385892139293 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) = (4685897940550256294009062782646956584097518307487708566053771487470096013593774196978736270842647939663970569251374015346886774053811324582385892139293 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082P04AtanShifted.lo) = q11EdgeS003G037082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G037082P04AtanValue_exact : atanI q11EdgeS003G037082P04AtanArgument = q11EdgeS003G037082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G037082P04AtanArgument q11EdgeS003G037082P04AtanMagnitude q11EdgeS003G037082P04AtanPositive q11EdgeS003G037082P04AtanValue
    q11EdgeS003G037082P04AtanMagnitude_exact q11EdgeS003G037082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P04AtanArgument = N3.frac (8035025187465037298251) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (0 : Int) * 2682114490150000000000 ≤ (8035025187465037298251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8035025187465037298251 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G037082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082P04AtanPositive.lo = N3.frac (4685897940546841047362109532182126611624918207841409391299186558380577366215175853895367539254889945798583014986238955507691227682893676884195260030691) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_b4ca2ff621b49052
  have hBridge10 : q11EdgeS003G037082P04AtanPositive.hi = N3.frac (4685897940550256294009062782646956584097518307487708566053771487470096013593774196978736270842647939663970569251374015346886774053811324582385892139293) (((330448150634765625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_2ff8f5eec94277b8
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1372875778205 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) ≤ (4685897940546841047362109532182126611624918207841409391299186558380577366215175853895367539254889945798583014986238955507691227682893676884195260030691 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1843001154995923389178966510455003480439278906015822936570334806062158795332917889459441598106231447894324645163872475505796193999314204168653128073216 rfl
  have hInt13 : (4685897940546841047362109532182126611624918207841409391299186558380577366215175853895367539254889945798583014986238955507691227682893676884195260030691 : Int) * 1099511627776 < ((1372875778205 : Int)+1) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1909850598960570160992598000504287547844804869834647545056896345043178248239930854225523760155816848241402130610058530895530156336685795831346871926783 rfl
  have hBridge14 : (rdn q11EdgeS003G037082P04AtanPositive.lo) = N3.frac (1372875778205) 1099511627776 := root129_rdn_cert (1372875778205 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1372875778207 : Int)-1) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) < (4685897940550256294009062782646956584097518307487708566053771487470096013593774196978736270842647939663970569251374015346886774053811324582385892139293 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1845252801087524248566833671917519573357402618864513157397285254505241300651334087450697069132675166908778997671001465761822131145795683852009359802367 rfl
  have hInt17 : (4685897940550256294009062782646956584097518307487708566053771487470096013593774196978736270842647939663970569251374015346886774053811324582385892139293 : Int) * 1099511627776 ≤ (1372875778207 : Int) * ((330448150634765625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1907598952868969301604730839041771454926681156985957324229945896600095742921514656234268289129373129226947778102929540639504219190204316147990640197632 rfl
  have hBridge18 : (rup q11EdgeS003G037082P04AtanPositive.hi) = N3.frac (1372875778207) 1099511627776 := root129_rup_cert (1372875778207 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G037082P04AtanValue.lo = N3.frac (1372875778205) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G037082P04AtanValue.hi = N3.frac (1372875778207) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1372875778205 : Int) * 1099511627776 = (1372875778205 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G037082P04AtanPositive.lo) = q11EdgeS003G037082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1372875778207 : Int) * 1099511627776 = (1372875778207 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G037082P04AtanPositive.hi) = q11EdgeS003G037082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G037082P04 : EV := ⟨⟨((-91649175273 : Rat) / 549755813888), ((-183298350535 : Rat) / 1099511627776)⟩, ⟨((260460474357 : Rat) / 549755813888), ((32557559295 : Rat) / 68719476736)⟩, ⟨((1372875778205 : Rat) / 1099511627776), ((1372875778207 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G037082P04AtU_exact : edge q11EdgeS003G037082P04U q11EdgeS003G037082Y = q11EdgeS003G037082P04 := by
  refine q11Edge082_exact q11EdgeS003G037082P04U q11EdgeS003G037082Y q11EdgeS003G037082P04LogArgument q11EdgeS003G037082P04AtanArgument q11EdgeS003G037082P04LogValue q11EdgeS003G037082P04AtanValue q11EdgeS003G037082P04
    q11EdgeS003G037082P04LogArgument_exact q11EdgeS003G037082P04AtanArgument_exact q11EdgeS003G037082P04LogValue_exact q11EdgeS003G037082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P04U = N3.frac (8035025187465037298251) (5274355490485406245000) := rfl
  have hBridge5 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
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
  have hInt17 : 0 < (5274355490485406245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5274355490485406244999 rfl
  have hInt18 : (0 : Int) * 5274355490485406245000 ≤ (8035025187465037298251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8035025187465037298251 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G037082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1054871098097081249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054871098097081248 rfl
  have hInt22 : (0 : Int) * 1054871098097081249 ≤ (536422898030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536422898030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G037082P04LogValue.lo = N3.frac (260460474357) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G037082P04LogValue.hi = N3.frac (32557559295) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (260460474357 : Int) * (549755813888 : Int) = (260460474357 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P04LogValue.lo) = N3.frac (260460474357) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (32557559295 : Int) * (68719476736 : Int) = (32557559295 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P04LogValue.hi) = N3.frac (32557559295) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G037082P04AtanValue.lo = N3.frac (1372875778205) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G037082P04AtanValue.hi = N3.frac (1372875778207) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((260460474357 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-289295339531 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P04LogValue.lo) - (1 : Rat)) = N3.frac (-289295339531) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2899607595406445950406292930560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8035025187465037298251 : Int) * (-289295339531 : Int) * (2899607595406445950406292930560000 : Int) = (-2324495339747834890389101957460281 : Int) * 5274355490485406245000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2324495339747834890389101957460281) (2899607595406445950406292930560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (536422898030000000 : Int) * (1372875778205 : Int) * (9061273735645143595019665408 : Int) = (5753453152968106339344921875 : Int) * 1054871098097081249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G037082Y * q11EdgeS003G037082P04AtanValue.lo) = N3.frac (5753453152968106339344921875) (9061273735645143595019665408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2899607595406445950406292930560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2899607595406445950406292930560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2324495339747834890389101957460281 : Int) * 9061273735645143595019665408 + (5753453152968106339344921875 : Int) * 2899607595406445950406292930560000) * (2899607595406445950406292930560000 : Int) = (-483390330798040861798726957460281 : Int) * 2899607595406445950406292930560000 * 9061273735645143595019665408 := rfl
  have hBridge57 : ((q11EdgeS003G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P04AtanValue.lo)) = N3.frac (-483390330798040861798726957460281) (2899607595406445950406292930560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((32557559295 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-36161917441 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P04LogValue.hi) - (1 : Rat)) = N3.frac (-36161917441) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (362450949425805743800786616320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8035025187465037298251 : Int) * (-36161917441 : Int) * (362450949425805743800786616320000 : Int) = (-290561917465466226853338355695691 : Int) * 5274355490485406245000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS003G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P04LogValue.hi) - (1 : Rat))) = N3.frac (-290561917465466226853338355695691) (362450949425805743800786616320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (536422898030000000 : Int) * (1372875778207 : Int) * (9061273735645143595019665408 : Int) = (5753453152976487947126640625 : Int) * 1054871098097081249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G037082Y * q11EdgeS003G037082P04AtanValue.hi) = N3.frac (5753453152976487947126640625) (9061273735645143595019665408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (362450949425805743800786616320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (362450949425805743800786616320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-290561917465466226853338355695691 : Int) * 9061273735645143595019665408 + (5753453152976487947126640625 : Int) * 362450949425805743800786616320000) * (362450949425805743800786616320000 : Int) = (-60423791346406708968272730695691 : Int) * 362450949425805743800786616320000 * 9061273735645143595019665408 := rfl
  have hBridge77 : ((q11EdgeS003G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P04AtanValue.hi)) = N3.frac (-60423791346406708968272730695691) (362450949425805743800786616320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2899607595406445950406292930560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-183298350546 : Int) * 2899607595406445950406292930560000 ≤ (-483390330798040861798726957460281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1721856097494680428423046909394944 rfl
  have hInt80 : (-483390330798040861798726957460281 : Int) * 1099511627776 < ((-183298350546 : Int)+1) * 2899607595406445950406292930560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1177751497911765521983246021165055 rfl
  have hBridge81 : (rdn ((q11EdgeS003G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P04AtanValue.lo))) = N3.frac (-183298350546) 1099511627776 := root129_rdn_cert (-183298350546 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (362450949425805743800786616320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-183298350535 : Int)-1) * 362450949425805743800786616320000 < (-60423791346406708968272730695691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272325885206146484429006028406783 rfl
  have hInt84 : (-60423791346406708968272730695691 : Int) * 1099511627776 ≤ (-183298350535 : Int) * 362450949425805743800786616320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90125064219659259371780587913216 rfl
  have hBridge85 : (rup ((q11EdgeS003G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P04AtanValue.hi))) = N3.frac (-183298350535) 1099511627776 := root129_rup_cert (-183298350535 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G037082P04.g.lo = N3.frac (-91649175273) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-183298350546 : Int) * 549755813888 = (-91649175273 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P04AtanValue.lo))) = q11EdgeS003G037082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G037082P04.g.hi = N3.frac (-183298350535) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-183298350535 : Int) * 1099511627776 = (-183298350535 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P04AtanValue.hi))) = q11EdgeS003G037082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G037082P04.l.lo = N3.frac (260460474357) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (260460474357 : Int) * 549755813888 = (260460474357 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P04LogValue.lo) = q11EdgeS003G037082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G037082P04.l.hi = N3.frac (32557559295) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (32557559295 : Int) * 68719476736 = (32557559295 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P04LogValue.hi) = q11EdgeS003G037082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G037082P04.a.lo = N3.frac (1372875778205) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1372875778205 : Int) * 1099511627776 = (1372875778205 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G037082P04AtanValue.lo = q11EdgeS003G037082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G037082P04.a.hi = N3.frac (1372875778207) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1372875778207 : Int) * 1099511627776 = (1372875778207 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G037082P04AtanValue.hi = q11EdgeS003G037082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G037082P04_exact : edge (q11EdgeS003G037082X - pinnedEdge 4) q11EdgeS003G037082Y = q11EdgeS003G037082P04 := by
  rw [q11EdgeS003G037082P04U_exact]
  exact q11EdgeS003G037082P04AtU_exact

end Li2Lean.P0.Q11Data
end
