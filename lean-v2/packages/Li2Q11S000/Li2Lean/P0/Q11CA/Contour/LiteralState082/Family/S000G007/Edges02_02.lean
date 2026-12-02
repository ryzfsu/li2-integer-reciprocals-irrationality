/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G007.Coordinates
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
def q11EdgeS000G007082P02U : Rat := ((9531892420662555781669 : Rat) / 5000165455763525405000)
def q11EdgeS000G007082P02LogArgument : Rat := ((90861311451931795148477312261783019596425561 : Rat) / 25001654585010863733774739594080414025000000)
def q11EdgeS000G007082P02AtanArgument : Rat := ((9531892420662555781669 : Rat) / 65866021950000000000)
theorem q11EdgeS000G007082P02U_exact : q11EdgeS000G007082X - pinnedEdge 2 = q11EdgeS000G007082P02U := by
  have hBridge1 : q11EdgeS000G007082X = N3.frac (12031975148544318484169) (5000165455763525405000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031975148544318484169 : Int) * 32 - (16 : Int) * 5000165455763525405000) * (5000165455763525405000 : Int) = (9531892420662555781669 : Int) * 5000165455763525405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G007082X - pinnedEdge 2) = N3.frac (9531892420662555781669) (5000165455763525405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G007082P02U = N3.frac (9531892420662555781669) (5000165455763525405000) := rfl
  have hInt9 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9531892420662555781669 : Int) * 5000165455763525405000 = (9531892420662555781669 : Int) * 5000165455763525405000 := rfl
  have hBridge12 : (q11EdgeS000G007082X - pinnedEdge 2) = q11EdgeS000G007082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G007082P02LogArgument_exact : q11EdgeS000G007082P02U ^ 2 + q11EdgeS000G007082Y ^ 2 = q11EdgeS000G007082P02LogArgument := by
  have hBridge1 : q11EdgeS000G007082P02U = N3.frac (9531892420662555781669) (5000165455763525405000) := rfl
  have hInt2 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9531892420662555781669 : Int) * (9531892420662555781669 : Int) * (25001654585010863733774739594080414025000000 : Int) = (90856973119084277266674812261783019596425561 : Int) * 5000165455763525405000 * 5000165455763525405000 := rfl
  have hBridge6 : (q11EdgeS000G007082P02U * q11EdgeS000G007082P02U) = N3.frac (90856973119084277266674812261783019596425561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P02U ^ 2) = (q11EdgeS000G007082P02U * q11EdgeS000G007082P02U) := pow_two q11EdgeS000G007082P02U
  have hBridge8 : (q11EdgeS000G007082P02U ^ 2) = N3.frac (90856973119084277266674812261783019596425561) (25001654585010863733774739594080414025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt10 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000066183400434549350989583763216561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13173204390000000 : Int) * (13173204390000000 : Int) * (1000066183400434549350989583763216561 : Int) = (173533313900715272100000000000000 : Int) * 1000033091152705081 * 1000033091152705081 := rfl
  have hBridge14 : (q11EdgeS000G007082Y * q11EdgeS000G007082Y) = N3.frac (173533313900715272100000000000000) (1000066183400434549350989583763216561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G007082Y ^ 2) = (q11EdgeS000G007082Y * q11EdgeS000G007082Y) := pow_two q11EdgeS000G007082Y
  have hBridge16 : (q11EdgeS000G007082Y ^ 2) = N3.frac (173533313900715272100000000000000) (1000066183400434549350989583763216561) := hBridge15.trans hBridge14
  have hInt17 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000066183400434549350989583763216561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90856973119084277266674812261783019596425561 : Int) * 1000066183400434549350989583763216561 + (173533313900715272100000000000000 : Int) * 25001654585010863733774739594080414025000000) * (25001654585010863733774739594080414025000000 : Int) = (90861311451931795148477312261783019596425561 : Int) * 25001654585010863733774739594080414025000000 * 1000066183400434549350989583763216561 := rfl
  have hBridge21 : ((q11EdgeS000G007082P02U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = N3.frac (90861311451931795148477312261783019596425561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G007082P02LogArgument = N3.frac (90861311451931795148477312261783019596425561) (25001654585010863733774739594080414025000000) := rfl
  have hInt23 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90861311451931795148477312261783019596425561 : Int) * 25001654585010863733774739594080414025000000 = (90861311451931795148477312261783019596425561 : Int) * 25001654585010863733774739594080414025000000 := rfl
  have hBridge26 : ((q11EdgeS000G007082P02U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = q11EdgeS000G007082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G007082P02AtanArgument_exact : q11EdgeS000G007082P02U / q11EdgeS000G007082Y = q11EdgeS000G007082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G007082P02U = N3.frac (9531892420662555781669) (5000165455763525405000) := rfl
  have hBridge2 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13173204390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9531892420662555781669 : Int) * 1000033091152705081 * (65866021950000000000 : Int) = (9531892420662555781669 : Int) * 5000165455763525405000 * (13173204390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G007082P02U / q11EdgeS000G007082Y) = N3.frac (9531892420662555781669) (65866021950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G007082P02AtanArgument = N3.frac (9531892420662555781669) (65866021950000000000) := rfl
  have hInt10 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9531892420662555781669 : Int) * 65866021950000000000 = (9531892420662555781669 : Int) * 65866021950000000000 := rfl
  have hBridge13 : (q11EdgeS000G007082P02U / q11EdgeS000G007082Y) = q11EdgeS000G007082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G007082P02LogK : Int := 2
def q11EdgeS000G007082P02LogDown : Rat := ((998964569691 : Rat) / 1099511627776)
def q11EdgeS000G007082P02LogUp : Rat := ((249741142423 : Rat) / 274877906944)
def q11EdgeS000G007082P02LogY : Rat := ((-100547058085 : Rat) / 2098476197467)
theorem q11EdgeS000G007082P02LogK_exact : logRed q11EdgeS000G007082P02LogArgument = q11EdgeS000G007082P02LogK := by
  have hBridge1 : q11EdgeS000G007082P02LogArgument = N3.frac (90861311451931795148477312261783019596425561) (25001654585010863733774739594080414025000000) := rfl
  have hInt2 : (25001654585010863733774739594080414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12161246081824943489077245458261517872632041 : Int) * 90861311451931795148477312261783019596425561 + (-44196545637693493133043954127160390110771784 : Int) * 25001654585010863733774739594080414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G007082P02LogArgument.num = (90861311451931795148477312261783019596425561 : Int) ∧ q11EdgeS000G007082P02LogArgument.den = (25001654585010863733774739594080414025000000 : Nat) := N3.canonical hInt2 (12161246081824943489077245458261517872632041) (-44196545637693493133043954127160390110771784) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90861311451931795148477312261783019596425561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90861311451931795148477312261783019596425561 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90861311451931795148477312261783019596425561 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001654585010863733774739594080414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001654585010863733774739594080414025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001654585010863733774739594080414025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100006618340043454935098958376321656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90861311451931795148477312261783019596425561 : Int) * 1 * (100006618340043454935098958376321656100000000 : Int) = (90861311451931795148477312261783019596425561 : Int) * 25001654585010863733774739594080414025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G007082P02LogArgument / pow2z (2 : Int)) = N3.frac (90861311451931795148477312261783019596425561) (100006618340043454935098958376321656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100006618340043454935098958376321656100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100006618340043454935098958376321656099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (90861311451931795148477312261783019596425561 : Int) * 3 ≤ (4 : Int) * 100006618340043454935098958376321656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127442539004378434294963896719937565610723317 rfl
  have hBridge42 : (q11EdgeS000G007082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100006618340043454935098958376321656100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100006618340043454935098958376321656099999999 rfl
  have hInt45 : (2 : Int) * 100006618340043454935098958376321656100000000 ≤ (90861311451931795148477312261783019596425561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72570697675708475575234020032705746589276683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G007082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G007082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G007082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90861311451931795148477312261783019596425561 : Int) - (Nat.log2 25001654585010863733774739594080414025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G007082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G007082P02LogDown_exact : rdn (q11EdgeS000G007082P02LogArgument / pow2z q11EdgeS000G007082P02LogK) = q11EdgeS000G007082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G007082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G007082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P02LogArgument = N3.frac (90861311451931795148477312261783019596425561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100006618340043454935098958376321656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90861311451931795148477312261783019596425561 : Int) * 1 * (100006618340043454935098958376321656100000000 : Int) = (90861311451931795148477312261783019596425561 : Int) * 25001654585010863733774739594080414025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P02LogArgument / pow2z q11EdgeS000G007082P02LogK) = N3.frac (90861311451931795148477312261783019596425561) (100006618340043454935098958376321656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100006618340043454935098958376321656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998964569691 : Int) * 100006618340043454935098958376321656100000000 ≤ (90861311451931795148477312261783019596425561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62059389949987925854008883241389901223982336 rfl
  have hInt18 : (90861311451931795148477312261783019596425561 : Int) * 1099511627776 < ((998964569691 : Int)+1) * 100006618340043454935098958376321656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37947228390055529081090075134931754876017663 rfl
  have hBridge19 : (rdn (q11EdgeS000G007082P02LogArgument / pow2z q11EdgeS000G007082P02LogK)) = N3.frac (998964569691) 1099511627776 := root129_rdn_cert (998964569691 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082P02LogDown = N3.frac (998964569691) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998964569691 : Int) * 1099511627776 = (998964569691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G007082P02LogArgument / pow2z q11EdgeS000G007082P02LogK)) = q11EdgeS000G007082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082P02LogUp_exact : rup (q11EdgeS000G007082P02LogArgument / pow2z q11EdgeS000G007082P02LogK) = q11EdgeS000G007082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G007082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G007082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P02LogArgument = N3.frac (90861311451931795148477312261783019596425561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100006618340043454935098958376321656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90861311451931795148477312261783019596425561 : Int) * 1 * (100006618340043454935098958376321656100000000 : Int) = (90861311451931795148477312261783019596425561 : Int) * 25001654585010863733774739594080414025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P02LogArgument / pow2z q11EdgeS000G007082P02LogK) = N3.frac (90861311451931795148477312261783019596425561) (100006618340043454935098958376321656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100006618340043454935098958376321656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998964569692 : Int)-1) * 100006618340043454935098958376321656100000000 < (90861311451931795148477312261783019596425561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62059389949987925854008883241389901223982335 rfl
  have hInt18 : (90861311451931795148477312261783019596425561 : Int) * 1099511627776 ≤ (998964569692 : Int) * 100006618340043454935098958376321656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37947228390055529081090075134931754876017664 rfl
  have hBridge19 : (rup (q11EdgeS000G007082P02LogArgument / pow2z q11EdgeS000G007082P02LogK)) = N3.frac (998964569692) 1099511627776 := root129_rup_cert (998964569692 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082P02LogUp = N3.frac (249741142423) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998964569692 : Int) * 274877906944 = (249741142423 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G007082P02LogArgument / pow2z q11EdgeS000G007082P02LogK)) = q11EdgeS000G007082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082P02LogY_exact : logCoordinate q11EdgeS000G007082P02LogDown = q11EdgeS000G007082P02LogY := by
  have hBridge1 : q11EdgeS000G007082P02LogDown = N3.frac (998964569691) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((998964569691 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-100547058085 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G007082P02LogDown - (1 : Rat)) = N3.frac (-100547058085) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((998964569691 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2098476197467 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G007082P02LogDown + (1 : Rat)) = N3.frac (2098476197467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100547058085 : Int) * 1099511627776 * (2098476197467 : Int) = (-100547058085 : Int) * 1099511627776 * (2098476197467 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G007082P02LogDown - (1 : Rat)) / (q11EdgeS000G007082P02LogDown + (1 : Rat))) = N3.frac (-100547058085) (2098476197467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G007082P02LogDown = ((q11EdgeS000G007082P02LogDown - (1 : Rat)) / (q11EdgeS000G007082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G007082P02LogDown = N3.frac (-100547058085) (2098476197467) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G007082P02LogY = N3.frac (-100547058085) (2098476197467) := rfl
  have hInt23 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100547058085 : Int) * 2098476197467 = (-100547058085 : Int) * 2098476197467 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G007082P02LogDown = q11EdgeS000G007082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G007082P02LogH0 : Rat := ((1148434918620408413537889832044946429913614869624462116461259101450528225825569642588475419996130420208670564625822719955775132 : Rat) / 1147555527871012717325929595086515237197526020379780242439861889313379946895238745853605855205411919565763886466604201632238157)
def q11EdgeS000G007082P02LogH1 : Rat := ((86984757428110950798459523833469116529836312617225112510751692308210912177060666135851054593180539111 : Rat) / 260594721392809898331942688621247092456847148499717943668100450617787123750022848431905229642123061013)
def q11EdgeS000G007082P02LogH2 : Rat := ((59274839055101877874588579112573885227846240038530348370595530611517871991392 : Rat) / 295888116820737295558792857067562831600463669707706383139725958330269017437585)
def q11EdgeS000G007082P02LogH3 : Rat := ((1923214066485767282855271985178515441217334478068479 : Rat) / 13438457572400831877548291039113359448369372515953253)
def q11EdgeS000G007082P02LogH4 : Rat := ((48530613262697090624182004 : Rat) / 435956632782220398144392811)
def q11EdgeS000G007082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082P02LogP1 : Rat := ((10109710889548363867225 : Rat) / 4403602351335559577216089)
def q11EdgeS000G007082P02LogP2 : Rat := ((102206254270252770640538168356927957429200625 : Rat) / 19391713668688069087371271340711918395915400455921)
def q11EdgeS000G007082P02LogP3 : Rat := ((1033275681775923400973285705044866260165941143984702248865387015625 : Rat) / 85393395907860691358958977508676141876035691113335175509300420874536512969)
def q11EdgeS000G007082P02LogP4 : Rat := ((10446118411955562713617733502453211942081535684832779630724382878491253632959426500390625 : Rat) / 376038559008383691676684976365435919851150286435379428092497042738509558080841051128290374663958241)
def q11EdgeS000G007082P02LogP5 : Rat := ((105607237062858814039853817017741780497631225963978408001273434360238420767741764501702226153287976098134765625 : Rat) / 1655924282642153993255309661019502506778536825944848834689555395834603097972927483194236443297852697786095074266384129339449)
def q11EdgeS000G007082P02LogP6 : Rat := ((1067658634549499322691072823553548948860676643024590177152883793576106294262240190708158282289734692940893302850791936812343994140625 : Rat) / 7292032064676639068588376425155967272804622462335902851958779840720960384169025112795841243906506849889512059222169343442796635708406475977905194961)
theorem q11EdgeS000G007082P02LogH6_exact : hsum (q11EdgeS000G007082P02LogY ^ 2) 6 0 = q11EdgeS000G007082P02LogH6 := by
  have hBridge1 : q11EdgeS000G007082P02LogY = N3.frac (-100547058085) (2098476197467) := rfl
  have hInt2 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100547058085 : Int) * (-100547058085 : Int) * (4403602351335559577216089 : Int) = (10109710889548363867225 : Int) * 2098476197467 * 2098476197467 := rfl
  have hBridge6 : (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) = N3.frac (10109710889548363867225) (4403602351335559577216089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P02LogY ^ 2) = (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) := pow_two q11EdgeS000G007082P02LogY
  have hBridge8 : (q11EdgeS000G007082P02LogY ^ 2) = N3.frac (10109710889548363867225) (4403602351335559577216089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G007082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G007082P02LogH5_exact : hsum (q11EdgeS000G007082P02LogY ^ 2) 5 1 = q11EdgeS000G007082P02LogH5 := by
  have hBridge1 : q11EdgeS000G007082P02LogY = N3.frac (-100547058085) (2098476197467) := rfl
  have hInt2 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100547058085 : Int) * (-100547058085 : Int) * (4403602351335559577216089 : Int) = (10109710889548363867225 : Int) * 2098476197467 * 2098476197467 := rfl
  have hBridge6 : (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) = N3.frac (10109710889548363867225) (4403602351335559577216089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P02LogY ^ 2) = (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) := pow_two q11EdgeS000G007082P02LogY
  have hBridge8 : (q11EdgeS000G007082P02LogY ^ 2) = N3.frac (10109710889548363867225) (4403602351335559577216089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10109710889548363867225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4403602351335559577216089 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G007082P02LogY ^ 2) * q11EdgeS000G007082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082P02LogY ^ 2) * q11EdgeS000G007082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082P02LogY ^ 2) * q11EdgeS000G007082P02LogH6)) = q11EdgeS000G007082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P02LogY ^ 2) 5 0 q11EdgeS000G007082P02LogH6 q11EdgeS000G007082P02LogH5 q11EdgeS000G007082P02LogH6_exact hBridge32
theorem q11EdgeS000G007082P02LogH4_exact : hsum (q11EdgeS000G007082P02LogY ^ 2) 4 2 = q11EdgeS000G007082P02LogH4 := by
  have hBridge1 : q11EdgeS000G007082P02LogY = N3.frac (-100547058085) (2098476197467) := rfl
  have hInt2 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100547058085 : Int) * (-100547058085 : Int) * (4403602351335559577216089 : Int) = (10109710889548363867225 : Int) * 2098476197467 * 2098476197467 := rfl
  have hBridge6 : (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) = N3.frac (10109710889548363867225) (4403602351335559577216089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P02LogY ^ 2) = (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) := pow_two q11EdgeS000G007082P02LogY
  have hBridge8 : (q11EdgeS000G007082P02LogY ^ 2) = N3.frac (10109710889548363867225) (4403602351335559577216089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P02LogH4 = N3.frac (48530613262697090624182004) (435956632782220398144392811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48439625864691155349376979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10109710889548363867225 : Int) * (1 : Int) * (48439625864691155349376979 : Int) = (10109710889548363867225 : Int) * 4403602351335559577216089 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G007082P02LogY ^ 2) * q11EdgeS000G007082P02LogH5) = N3.frac (10109710889548363867225) (48439625864691155349376979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48439625864691155349376979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435956632782220398144392811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48439625864691155349376979 + (10109710889548363867225 : Int) * 9) * (435956632782220398144392811 : Int) = (48530613262697090624182004 : Int) * 9 * 48439625864691155349376979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082P02LogY ^ 2) * q11EdgeS000G007082P02LogH5)) = N3.frac (48530613262697090624182004) (435956632782220398144392811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435956632782220398144392811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435956632782220398144392811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48530613262697090624182004 : Int) * 435956632782220398144392811 = (48530613262697090624182004 : Int) * 435956632782220398144392811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082P02LogY ^ 2) * q11EdgeS000G007082P02LogH5)) = q11EdgeS000G007082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P02LogY ^ 2) 4 1 q11EdgeS000G007082P02LogH5 q11EdgeS000G007082P02LogH4 q11EdgeS000G007082P02LogH5_exact hBridge32
theorem q11EdgeS000G007082P02LogH3_exact : hsum (q11EdgeS000G007082P02LogY ^ 2) 3 3 = q11EdgeS000G007082P02LogH3 := by
  have hBridge1 : q11EdgeS000G007082P02LogY = N3.frac (-100547058085) (2098476197467) := rfl
  have hInt2 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100547058085 : Int) * (-100547058085 : Int) * (4403602351335559577216089 : Int) = (10109710889548363867225 : Int) * 2098476197467 * 2098476197467 := rfl
  have hBridge6 : (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) = N3.frac (10109710889548363867225) (4403602351335559577216089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P02LogY ^ 2) = (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) := pow_two q11EdgeS000G007082P02LogY
  have hBridge8 : (q11EdgeS000G007082P02LogY ^ 2) = N3.frac (10109710889548363867225) (4403602351335559577216089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P02LogH3 = N3.frac (1923214066485767282855271985178515441217334478068479) (13438457572400831877548291039113359448369372515953253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P02LogH4 = N3.frac (48530613262697090624182004) (435956632782220398144392811) := rfl
  have hInt19 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435956632782220398144392811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1919779653200118839649755862730479921195624645136179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10109710889548363867225 : Int) * (48530613262697090624182004 : Int) * (1919779653200118839649755862730479921195624645136179 : Int) = (490630469378349029359446064005074288815690418900 : Int) * 4403602351335559577216089 * 435956632782220398144392811 := rfl
  have hBridge23 : ((q11EdgeS000G007082P02LogY ^ 2) * q11EdgeS000G007082P02LogH4) = N3.frac (490630469378349029359446064005074288815690418900) (1919779653200118839649755862730479921195624645136179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1919779653200118839649755862730479921195624645136179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13438457572400831877548291039113359448369372515953253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1919779653200118839649755862730479921195624645136179 + (490630469378349029359446064005074288815690418900 : Int) * 7) * (13438457572400831877548291039113359448369372515953253 : Int) = (1923214066485767282855271985178515441217334478068479 : Int) * 7 * 1919779653200118839649755862730479921195624645136179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082P02LogY ^ 2) * q11EdgeS000G007082P02LogH4)) = N3.frac (1923214066485767282855271985178515441217334478068479) (13438457572400831877548291039113359448369372515953253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13438457572400831877548291039113359448369372515953253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13438457572400831877548291039113359448369372515953253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1923214066485767282855271985178515441217334478068479 : Int) * 13438457572400831877548291039113359448369372515953253 = (1923214066485767282855271985178515441217334478068479 : Int) * 13438457572400831877548291039113359448369372515953253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082P02LogY ^ 2) * q11EdgeS000G007082P02LogH4)) = q11EdgeS000G007082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P02LogY ^ 2) 3 2 q11EdgeS000G007082P02LogH4 q11EdgeS000G007082P02LogH3 q11EdgeS000G007082P02LogH4_exact hBridge32
theorem q11EdgeS000G007082P02LogH2_exact : hsum (q11EdgeS000G007082P02LogY ^ 2) 2 4 = q11EdgeS000G007082P02LogH2 := by
  have hBridge1 : q11EdgeS000G007082P02LogY = N3.frac (-100547058085) (2098476197467) := rfl
  have hInt2 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100547058085 : Int) * (-100547058085 : Int) * (4403602351335559577216089 : Int) = (10109710889548363867225 : Int) * 2098476197467 * 2098476197467 := rfl
  have hBridge6 : (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) = N3.frac (10109710889548363867225) (4403602351335559577216089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P02LogY ^ 2) = (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) := pow_two q11EdgeS000G007082P02LogY
  have hBridge8 : (q11EdgeS000G007082P02LogY ^ 2) = N3.frac (10109710889548363867225) (4403602351335559577216089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P02LogH2 = N3.frac (59274839055101877874588579112573885227846240038530348370595530611517871991392) (295888116820737295558792857067562831600463669707706383139725958330269017437585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P02LogH3 = N3.frac (1923214066485767282855271985178515441217334478068479) (13438457572400831877548291039113359448369372515953253) := rfl
  have hInt19 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13438457572400831877548291039113359448369372515953253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59177623364147459111758571413512566320092733941541276627945191666053803487517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10109710889548363867225 : Int) * (1923214066485767282855271985178515441217334478068479 : Int) * (59177623364147459111758571413512566320092733941541276627945191666053803487517 : Int) = (19443138190883752566001539812263781550701219397814348530067789092813700775 : Int) * 4403602351335559577216089 * 13438457572400831877548291039113359448369372515953253 := rfl
  have hBridge23 : ((q11EdgeS000G007082P02LogY ^ 2) * q11EdgeS000G007082P02LogH3) = N3.frac (19443138190883752566001539812263781550701219397814348530067789092813700775) (59177623364147459111758571413512566320092733941541276627945191666053803487517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59177623364147459111758571413512566320092733941541276627945191666053803487517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (295888116820737295558792857067562831600463669707706383139725958330269017437585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59177623364147459111758571413512566320092733941541276627945191666053803487517 + (19443138190883752566001539812263781550701219397814348530067789092813700775 : Int) * 5) * (295888116820737295558792857067562831600463669707706383139725958330269017437585 : Int) = (59274839055101877874588579112573885227846240038530348370595530611517871991392 : Int) * 5 * 59177623364147459111758571413512566320092733941541276627945191666053803487517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082P02LogY ^ 2) * q11EdgeS000G007082P02LogH3)) = N3.frac (59274839055101877874588579112573885227846240038530348370595530611517871991392) (295888116820737295558792857067562831600463669707706383139725958330269017437585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (295888116820737295558792857067562831600463669707706383139725958330269017437585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (295888116820737295558792857067562831600463669707706383139725958330269017437585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59274839055101877874588579112573885227846240038530348370595530611517871991392 : Int) * 295888116820737295558792857067562831600463669707706383139725958330269017437585 = (59274839055101877874588579112573885227846240038530348370595530611517871991392 : Int) * 295888116820737295558792857067562831600463669707706383139725958330269017437585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082P02LogY ^ 2) * q11EdgeS000G007082P02LogH3)) = q11EdgeS000G007082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P02LogY ^ 2) 2 3 q11EdgeS000G007082P02LogH3 q11EdgeS000G007082P02LogH2 q11EdgeS000G007082P02LogH3_exact hBridge32
theorem q11EdgeS000G007082P02LogH1_exact : hsum (q11EdgeS000G007082P02LogY ^ 2) 1 5 = q11EdgeS000G007082P02LogH1 := by
  have hBridge1 : q11EdgeS000G007082P02LogY = N3.frac (-100547058085) (2098476197467) := rfl
  have hInt2 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100547058085 : Int) * (-100547058085 : Int) * (4403602351335559577216089 : Int) = (10109710889548363867225 : Int) * 2098476197467 * 2098476197467 := rfl
  have hBridge6 : (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) = N3.frac (10109710889548363867225) (4403602351335559577216089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P02LogY ^ 2) = (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) := pow_two q11EdgeS000G007082P02LogY
  have hBridge8 : (q11EdgeS000G007082P02LogY ^ 2) = N3.frac (10109710889548363867225) (4403602351335559577216089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P02LogH1 = N3.frac (86984757428110950798459523833469116529836312617225112510751692308210912177060666135851054593180539111) (260594721392809898331942688621247092456847148499717943668100450617787123750022848431905229642123061013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P02LogH2 = N3.frac (59274839055101877874588579112573885227846240038530348370595530611517871991392) (295888116820737295558792857067562831600463669707706383139725958330269017437585) := rfl
  have hInt19 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (295888116820737295558792857067562831600463669707706383139725958330269017437585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260594721392809898331942688621247092456847148499717943668100450617787123750022848431905229642123061013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10109710889548363867225 : Int) * (59274839055101877874588579112573885227846240038530348370595530611517871991392 : Int) * (260594721392809898331942688621247092456847148499717943668100450617787123750022848431905229642123061013 : Int) = (119850297174318021145294293053419044220596450652464621384875435615204260386383325215978045806185440 : Int) * 4403602351335559577216089 * 295888116820737295558792857067562831600463669707706383139725958330269017437585 := rfl
  have hBridge23 : ((q11EdgeS000G007082P02LogY ^ 2) * q11EdgeS000G007082P02LogH2) = N3.frac (119850297174318021145294293053419044220596450652464621384875435615204260386383325215978045806185440) (260594721392809898331942688621247092456847148499717943668100450617787123750022848431905229642123061013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (260594721392809898331942688621247092456847148499717943668100450617787123750022848431905229642123061013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (260594721392809898331942688621247092456847148499717943668100450617787123750022848431905229642123061013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 260594721392809898331942688621247092456847148499717943668100450617787123750022848431905229642123061013 + (119850297174318021145294293053419044220596450652464621384875435615204260386383325215978045806185440 : Int) * 3) * (260594721392809898331942688621247092456847148499717943668100450617787123750022848431905229642123061013 : Int) = (86984757428110950798459523833469116529836312617225112510751692308210912177060666135851054593180539111 : Int) * 3 * 260594721392809898331942688621247092456847148499717943668100450617787123750022848431905229642123061013 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082P02LogY ^ 2) * q11EdgeS000G007082P02LogH2)) = N3.frac (86984757428110950798459523833469116529836312617225112510751692308210912177060666135851054593180539111) (260594721392809898331942688621247092456847148499717943668100450617787123750022848431905229642123061013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (260594721392809898331942688621247092456847148499717943668100450617787123750022848431905229642123061013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (260594721392809898331942688621247092456847148499717943668100450617787123750022848431905229642123061013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86984757428110950798459523833469116529836312617225112510751692308210912177060666135851054593180539111 : Int) * 260594721392809898331942688621247092456847148499717943668100450617787123750022848431905229642123061013 = (86984757428110950798459523833469116529836312617225112510751692308210912177060666135851054593180539111 : Int) * 260594721392809898331942688621247092456847148499717943668100450617787123750022848431905229642123061013 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082P02LogY ^ 2) * q11EdgeS000G007082P02LogH2)) = q11EdgeS000G007082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P02LogY ^ 2) 1 4 q11EdgeS000G007082P02LogH2 q11EdgeS000G007082P02LogH1 q11EdgeS000G007082P02LogH2_exact hBridge32
theorem q11EdgeS000G007082P02LogH0_exact : hsum (q11EdgeS000G007082P02LogY ^ 2) 0 6 = q11EdgeS000G007082P02LogH0 := by
  have hBridge1 : q11EdgeS000G007082P02LogY = N3.frac (-100547058085) (2098476197467) := rfl
  have hInt2 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100547058085 : Int) * (-100547058085 : Int) * (4403602351335559577216089 : Int) = (10109710889548363867225 : Int) * 2098476197467 * 2098476197467 := rfl
  have hBridge6 : (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) = N3.frac (10109710889548363867225) (4403602351335559577216089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P02LogY ^ 2) = (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) := pow_two q11EdgeS000G007082P02LogY
  have hBridge8 : (q11EdgeS000G007082P02LogY ^ 2) = N3.frac (10109710889548363867225) (4403602351335559577216089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P02LogH0 = N3.frac (1148434918620408413537889832044946429913614869624462116461259101450528225825569642588475419996130420208670564625822719955775132) (1147555527871012717325929595086515237197526020379780242439861889313379946895238745853605855205411919565763886466604201632238157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P02LogH1 = N3.frac (86984757428110950798459523833469116529836312617225112510751692308210912177060666135851054593180539111) (260594721392809898331942688621247092456847148499717943668100450617787123750022848431905229642123061013) := rfl
  have hInt19 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (260594721392809898331942688621247092456847148499717943668100450617787123750022848431905229642123061013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1147555527871012717325929595086515237197526020379780242439861889313379946895238745853605855205411919565763886466604201632238157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10109710889548363867225 : Int) * (86984757428110950798459523833469116529836312617225112510751692308210912177060666135851054593180539111 : Int) * (1147555527871012717325929595086515237197526020379780242439861889313379946895238745853605855205411919565763886466604201632238157 : Int) = (879390749395696211960236958431192716088849244681874021397212137148278930330896734869564790718500642906678159218518323536975 : Int) * 4403602351335559577216089 * 260594721392809898331942688621247092456847148499717943668100450617787123750022848431905229642123061013 := rfl
  have hBridge23 : ((q11EdgeS000G007082P02LogY ^ 2) * q11EdgeS000G007082P02LogH1) = N3.frac (879390749395696211960236958431192716088849244681874021397212137148278930330896734869564790718500642906678159218518323536975) (1147555527871012717325929595086515237197526020379780242439861889313379946895238745853605855205411919565763886466604201632238157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1147555527871012717325929595086515237197526020379780242439861889313379946895238745853605855205411919565763886466604201632238157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1147555527871012717325929595086515237197526020379780242439861889313379946895238745853605855205411919565763886466604201632238157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1147555527871012717325929595086515237197526020379780242439861889313379946895238745853605855205411919565763886466604201632238157 + (879390749395696211960236958431192716088849244681874021397212137148278930330896734869564790718500642906678159218518323536975 : Int) * 1) * (1147555527871012717325929595086515237197526020379780242439861889313379946895238745853605855205411919565763886466604201632238157 : Int) = (1148434918620408413537889832044946429913614869624462116461259101450528225825569642588475419996130420208670564625822719955775132 : Int) * 1 * 1147555527871012717325929595086515237197526020379780242439861889313379946895238745853605855205411919565763886466604201632238157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082P02LogY ^ 2) * q11EdgeS000G007082P02LogH1)) = N3.frac (1148434918620408413537889832044946429913614869624462116461259101450528225825569642588475419996130420208670564625822719955775132) (1147555527871012717325929595086515237197526020379780242439861889313379946895238745853605855205411919565763886466604201632238157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1147555527871012717325929595086515237197526020379780242439861889313379946895238745853605855205411919565763886466604201632238157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1147555527871012717325929595086515237197526020379780242439861889313379946895238745853605855205411919565763886466604201632238157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1148434918620408413537889832044946429913614869624462116461259101450528225825569642588475419996130420208670564625822719955775132 : Int) * 1147555527871012717325929595086515237197526020379780242439861889313379946895238745853605855205411919565763886466604201632238157 = (1148434918620408413537889832044946429913614869624462116461259101450528225825569642588475419996130420208670564625822719955775132 : Int) * 1147555527871012717325929595086515237197526020379780242439861889313379946895238745853605855205411919565763886466604201632238157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082P02LogY ^ 2) * q11EdgeS000G007082P02LogH1)) = q11EdgeS000G007082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P02LogY ^ 2) 0 5 q11EdgeS000G007082P02LogH1 q11EdgeS000G007082P02LogH0 q11EdgeS000G007082P02LogH1_exact hBridge32
theorem q11EdgeS000G007082P02LogP0_exact : (q11EdgeS000G007082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G007082P02LogP0 := by
  have hBridge1 : q11EdgeS000G007082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G007082P02LogP1_exact : (q11EdgeS000G007082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G007082P02LogP1 := by
  have hBridge1 : q11EdgeS000G007082P02LogP1 = N3.frac (10109710889548363867225) (4403602351335559577216089) := rfl
  have hBridge2 : q11EdgeS000G007082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082P02LogY = N3.frac (-100547058085) (2098476197467) := rfl
  have hInt4 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100547058085 : Int) * (-100547058085 : Int) * (4403602351335559577216089 : Int) = (10109710889548363867225 : Int) * 2098476197467 * 2098476197467 := rfl
  have hBridge8 : (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) = N3.frac (10109710889548363867225) (4403602351335559577216089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P02LogY ^ 2) = (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) := pow_two q11EdgeS000G007082P02LogY
  have hBridge10 : (q11EdgeS000G007082P02LogY ^ 2) = N3.frac (10109710889548363867225) (4403602351335559577216089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10109710889548363867225 : Int) * (4403602351335559577216089 : Int) = (10109710889548363867225 : Int) * 1 * 4403602351335559577216089 := rfl
  have hBridge15 : (q11EdgeS000G007082P02LogP0 * (q11EdgeS000G007082P02LogY ^ 2)) = N3.frac (10109710889548363867225) (4403602351335559577216089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10109710889548363867225 : Int) * 4403602351335559577216089 = (10109710889548363867225 : Int) * 4403602351335559577216089 := rfl
  have hBridge19 : (q11EdgeS000G007082P02LogP0 * (q11EdgeS000G007082P02LogY ^ 2)) = q11EdgeS000G007082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P02LogY ^ 2) 0 q11EdgeS000G007082P02LogP0 q11EdgeS000G007082P02LogP1 q11EdgeS000G007082P02LogP0_exact hBridge19
theorem q11EdgeS000G007082P02LogP2_exact : (q11EdgeS000G007082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G007082P02LogP2 := by
  have hBridge1 : q11EdgeS000G007082P02LogP2 = N3.frac (102206254270252770640538168356927957429200625) (19391713668688069087371271340711918395915400455921) := rfl
  have hBridge2 : q11EdgeS000G007082P02LogP1 = N3.frac (10109710889548363867225) (4403602351335559577216089) := rfl
  have hBridge3 : q11EdgeS000G007082P02LogY = N3.frac (-100547058085) (2098476197467) := rfl
  have hInt4 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100547058085 : Int) * (-100547058085 : Int) * (4403602351335559577216089 : Int) = (10109710889548363867225 : Int) * 2098476197467 * 2098476197467 := rfl
  have hBridge8 : (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) = N3.frac (10109710889548363867225) (4403602351335559577216089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P02LogY ^ 2) = (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) := pow_two q11EdgeS000G007082P02LogY
  have hBridge10 : (q11EdgeS000G007082P02LogY ^ 2) = N3.frac (10109710889548363867225) (4403602351335559577216089) := hBridge9.trans hBridge8
  have hInt11 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19391713668688069087371271340711918395915400455921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10109710889548363867225 : Int) * (10109710889548363867225 : Int) * (19391713668688069087371271340711918395915400455921 : Int) = (102206254270252770640538168356927957429200625 : Int) * 4403602351335559577216089 * 4403602351335559577216089 := rfl
  have hBridge15 : (q11EdgeS000G007082P02LogP1 * (q11EdgeS000G007082P02LogY ^ 2)) = N3.frac (102206254270252770640538168356927957429200625) (19391713668688069087371271340711918395915400455921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19391713668688069087371271340711918395915400455921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19391713668688069087371271340711918395915400455921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102206254270252770640538168356927957429200625 : Int) * 19391713668688069087371271340711918395915400455921 = (102206254270252770640538168356927957429200625 : Int) * 19391713668688069087371271340711918395915400455921 := rfl
  have hBridge19 : (q11EdgeS000G007082P02LogP1 * (q11EdgeS000G007082P02LogY ^ 2)) = q11EdgeS000G007082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P02LogY ^ 2) 1 q11EdgeS000G007082P02LogP1 q11EdgeS000G007082P02LogP2 q11EdgeS000G007082P02LogP1_exact hBridge19
theorem q11EdgeS000G007082P02LogP3_exact : (q11EdgeS000G007082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G007082P02LogP3 := by
  have hBridge1 : q11EdgeS000G007082P02LogP3 = N3.frac (1033275681775923400973285705044866260165941143984702248865387015625) (85393395907860691358958977508676141876035691113335175509300420874536512969) := rfl
  have hBridge2 : q11EdgeS000G007082P02LogP2 = N3.frac (102206254270252770640538168356927957429200625) (19391713668688069087371271340711918395915400455921) := rfl
  have hBridge3 : q11EdgeS000G007082P02LogY = N3.frac (-100547058085) (2098476197467) := rfl
  have hInt4 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100547058085 : Int) * (-100547058085 : Int) * (4403602351335559577216089 : Int) = (10109710889548363867225 : Int) * 2098476197467 * 2098476197467 := rfl
  have hBridge8 : (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) = N3.frac (10109710889548363867225) (4403602351335559577216089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P02LogY ^ 2) = (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) := pow_two q11EdgeS000G007082P02LogY
  have hBridge10 : (q11EdgeS000G007082P02LogY ^ 2) = N3.frac (10109710889548363867225) (4403602351335559577216089) := hBridge9.trans hBridge8
  have hInt11 : (19391713668688069087371271340711918395915400455921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85393395907860691358958977508676141876035691113335175509300420874536512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102206254270252770640538168356927957429200625 : Int) * (10109710889548363867225 : Int) * (85393395907860691358958977508676141876035691113335175509300420874536512969 : Int) = (1033275681775923400973285705044866260165941143984702248865387015625 : Int) * 19391713668688069087371271340711918395915400455921 * 4403602351335559577216089 := rfl
  have hBridge15 : (q11EdgeS000G007082P02LogP2 * (q11EdgeS000G007082P02LogY ^ 2)) = N3.frac (1033275681775923400973285705044866260165941143984702248865387015625) (85393395907860691358958977508676141876035691113335175509300420874536512969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85393395907860691358958977508676141876035691113335175509300420874536512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85393395907860691358958977508676141876035691113335175509300420874536512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1033275681775923400973285705044866260165941143984702248865387015625 : Int) * 85393395907860691358958977508676141876035691113335175509300420874536512969 = (1033275681775923400973285705044866260165941143984702248865387015625 : Int) * 85393395907860691358958977508676141876035691113335175509300420874536512969 := rfl
  have hBridge19 : (q11EdgeS000G007082P02LogP2 * (q11EdgeS000G007082P02LogY ^ 2)) = q11EdgeS000G007082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P02LogY ^ 2) 2 q11EdgeS000G007082P02LogP2 q11EdgeS000G007082P02LogP3 q11EdgeS000G007082P02LogP2_exact hBridge19
theorem q11EdgeS000G007082P02LogP4_exact : (q11EdgeS000G007082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G007082P02LogP4 := by
  have hBridge1 : q11EdgeS000G007082P02LogP4 = N3.frac (10446118411955562713617733502453211942081535684832779630724382878491253632959426500390625) (376038559008383691676684976365435919851150286435379428092497042738509558080841051128290374663958241) := rfl
  have hBridge2 : q11EdgeS000G007082P02LogP3 = N3.frac (1033275681775923400973285705044866260165941143984702248865387015625) (85393395907860691358958977508676141876035691113335175509300420874536512969) := rfl
  have hBridge3 : q11EdgeS000G007082P02LogY = N3.frac (-100547058085) (2098476197467) := rfl
  have hInt4 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100547058085 : Int) * (-100547058085 : Int) * (4403602351335559577216089 : Int) = (10109710889548363867225 : Int) * 2098476197467 * 2098476197467 := rfl
  have hBridge8 : (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) = N3.frac (10109710889548363867225) (4403602351335559577216089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P02LogY ^ 2) = (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) := pow_two q11EdgeS000G007082P02LogY
  have hBridge10 : (q11EdgeS000G007082P02LogY ^ 2) = N3.frac (10109710889548363867225) (4403602351335559577216089) := hBridge9.trans hBridge8
  have hInt11 : (85393395907860691358958977508676141876035691113335175509300420874536512969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (376038559008383691676684976365435919851150286435379428092497042738509558080841051128290374663958241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1033275681775923400973285705044866260165941143984702248865387015625 : Int) * (10109710889548363867225 : Int) * (376038559008383691676684976365435919851150286435379428092497042738509558080841051128290374663958241 : Int) = (10446118411955562713617733502453211942081535684832779630724382878491253632959426500390625 : Int) * 85393395907860691358958977508676141876035691113335175509300420874536512969 * 4403602351335559577216089 := rfl
  have hBridge15 : (q11EdgeS000G007082P02LogP3 * (q11EdgeS000G007082P02LogY ^ 2)) = N3.frac (10446118411955562713617733502453211942081535684832779630724382878491253632959426500390625) (376038559008383691676684976365435919851150286435379428092497042738509558080841051128290374663958241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (376038559008383691676684976365435919851150286435379428092497042738509558080841051128290374663958241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (376038559008383691676684976365435919851150286435379428092497042738509558080841051128290374663958241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10446118411955562713617733502453211942081535684832779630724382878491253632959426500390625 : Int) * 376038559008383691676684976365435919851150286435379428092497042738509558080841051128290374663958241 = (10446118411955562713617733502453211942081535684832779630724382878491253632959426500390625 : Int) * 376038559008383691676684976365435919851150286435379428092497042738509558080841051128290374663958241 := rfl
  have hBridge19 : (q11EdgeS000G007082P02LogP3 * (q11EdgeS000G007082P02LogY ^ 2)) = q11EdgeS000G007082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P02LogY ^ 2) 3 q11EdgeS000G007082P02LogP3 q11EdgeS000G007082P02LogP4 q11EdgeS000G007082P02LogP3_exact hBridge19
theorem q11EdgeS000G007082P02LogP5_exact : (q11EdgeS000G007082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G007082P02LogP5 := by
  have hBridge1 : q11EdgeS000G007082P02LogP5 = N3.frac (105607237062858814039853817017741780497631225963978408001273434360238420767741764501702226153287976098134765625) (1655924282642153993255309661019502506778536825944848834689555395834603097972927483194236443297852697786095074266384129339449) := rfl
  have hBridge2 : q11EdgeS000G007082P02LogP4 = N3.frac (10446118411955562713617733502453211942081535684832779630724382878491253632959426500390625) (376038559008383691676684976365435919851150286435379428092497042738509558080841051128290374663958241) := rfl
  have hBridge3 : q11EdgeS000G007082P02LogY = N3.frac (-100547058085) (2098476197467) := rfl
  have hInt4 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100547058085 : Int) * (-100547058085 : Int) * (4403602351335559577216089 : Int) = (10109710889548363867225 : Int) * 2098476197467 * 2098476197467 := rfl
  have hBridge8 : (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) = N3.frac (10109710889548363867225) (4403602351335559577216089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P02LogY ^ 2) = (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) := pow_two q11EdgeS000G007082P02LogY
  have hBridge10 : (q11EdgeS000G007082P02LogY ^ 2) = N3.frac (10109710889548363867225) (4403602351335559577216089) := hBridge9.trans hBridge8
  have hInt11 : (376038559008383691676684976365435919851150286435379428092497042738509558080841051128290374663958241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1655924282642153993255309661019502506778536825944848834689555395834603097972927483194236443297852697786095074266384129339449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10446118411955562713617733502453211942081535684832779630724382878491253632959426500390625 : Int) * (10109710889548363867225 : Int) * (1655924282642153993255309661019502506778536825944848834689555395834603097972927483194236443297852697786095074266384129339449 : Int) = (105607237062858814039853817017741780497631225963978408001273434360238420767741764501702226153287976098134765625 : Int) * 376038559008383691676684976365435919851150286435379428092497042738509558080841051128290374663958241 * 4403602351335559577216089 := rfl
  have hBridge15 : (q11EdgeS000G007082P02LogP4 * (q11EdgeS000G007082P02LogY ^ 2)) = N3.frac (105607237062858814039853817017741780497631225963978408001273434360238420767741764501702226153287976098134765625) (1655924282642153993255309661019502506778536825944848834689555395834603097972927483194236443297852697786095074266384129339449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1655924282642153993255309661019502506778536825944848834689555395834603097972927483194236443297852697786095074266384129339449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1655924282642153993255309661019502506778536825944848834689555395834603097972927483194236443297852697786095074266384129339449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105607237062858814039853817017741780497631225963978408001273434360238420767741764501702226153287976098134765625 : Int) * 1655924282642153993255309661019502506778536825944848834689555395834603097972927483194236443297852697786095074266384129339449 = (105607237062858814039853817017741780497631225963978408001273434360238420767741764501702226153287976098134765625 : Int) * 1655924282642153993255309661019502506778536825944848834689555395834603097972927483194236443297852697786095074266384129339449 := rfl
  have hBridge19 : (q11EdgeS000G007082P02LogP4 * (q11EdgeS000G007082P02LogY ^ 2)) = q11EdgeS000G007082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P02LogY ^ 2) 4 q11EdgeS000G007082P02LogP4 q11EdgeS000G007082P02LogP5 q11EdgeS000G007082P02LogP4_exact hBridge19
theorem q11EdgeS000G007082P02LogP6_exact : (q11EdgeS000G007082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G007082P02LogP6 := by
  have hBridge1 : q11EdgeS000G007082P02LogP6 = N3.frac (1067658634549499322691072823553548948860676643024590177152883793576106294262240190708158282289734692940893302850791936812343994140625) (7292032064676639068588376425155967272804622462335902851958779840720960384169025112795841243906506849889512059222169343442796635708406475977905194961) := rfl
  have hBridge2 : q11EdgeS000G007082P02LogP5 = N3.frac (105607237062858814039853817017741780497631225963978408001273434360238420767741764501702226153287976098134765625) (1655924282642153993255309661019502506778536825944848834689555395834603097972927483194236443297852697786095074266384129339449) := rfl
  have hBridge3 : q11EdgeS000G007082P02LogY = N3.frac (-100547058085) (2098476197467) := rfl
  have hInt4 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100547058085 : Int) * (-100547058085 : Int) * (4403602351335559577216089 : Int) = (10109710889548363867225 : Int) * 2098476197467 * 2098476197467 := rfl
  have hBridge8 : (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) = N3.frac (10109710889548363867225) (4403602351335559577216089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P02LogY ^ 2) = (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) := pow_two q11EdgeS000G007082P02LogY
  have hBridge10 : (q11EdgeS000G007082P02LogY ^ 2) = N3.frac (10109710889548363867225) (4403602351335559577216089) := hBridge9.trans hBridge8
  have hInt11 : (1655924282642153993255309661019502506778536825944848834689555395834603097972927483194236443297852697786095074266384129339449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7292032064676639068588376425155967272804622462335902851958779840720960384169025112795841243906506849889512059222169343442796635708406475977905194961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (105607237062858814039853817017741780497631225963978408001273434360238420767741764501702226153287976098134765625 : Int) * (10109710889548363867225 : Int) * (7292032064676639068588376425155967272804622462335902851958779840720960384169025112795841243906506849889512059222169343442796635708406475977905194961 : Int) = (1067658634549499322691072823553548948860676643024590177152883793576106294262240190708158282289734692940893302850791936812343994140625 : Int) * 1655924282642153993255309661019502506778536825944848834689555395834603097972927483194236443297852697786095074266384129339449 * 4403602351335559577216089 := rfl
  have hBridge15 : (q11EdgeS000G007082P02LogP5 * (q11EdgeS000G007082P02LogY ^ 2)) = N3.frac (1067658634549499322691072823553548948860676643024590177152883793576106294262240190708158282289734692940893302850791936812343994140625) (7292032064676639068588376425155967272804622462335902851958779840720960384169025112795841243906506849889512059222169343442796635708406475977905194961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7292032064676639068588376425155967272804622462335902851958779840720960384169025112795841243906506849889512059222169343442796635708406475977905194961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7292032064676639068588376425155967272804622462335902851958779840720960384169025112795841243906506849889512059222169343442796635708406475977905194961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1067658634549499322691072823553548948860676643024590177152883793576106294262240190708158282289734692940893302850791936812343994140625 : Int) * 7292032064676639068588376425155967272804622462335902851958779840720960384169025112795841243906506849889512059222169343442796635708406475977905194961 = (1067658634549499322691072823553548948860676643024590177152883793576106294262240190708158282289734692940893302850791936812343994140625 : Int) * 7292032064676639068588376425155967272804622462335902851958779840720960384169025112795841243906506849889512059222169343442796635708406475977905194961 := rfl
  have hBridge19 : (q11EdgeS000G007082P02LogP5 * (q11EdgeS000G007082P02LogY ^ 2)) = q11EdgeS000G007082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P02LogY ^ 2) 5 q11EdgeS000G007082P02LogP5 q11EdgeS000G007082P02LogP6 q11EdgeS000G007082P02LogP5_exact hBridge19
def q11EdgeS000G007082P02LogPositive : QI := ⟨((1418801324953 : Rat) / 1099511627776), ((1418801324955 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082P02LogPositive_exact : logPos q11EdgeS000G007082P02LogArgument q11EdgeS000G007082P02LogK = q11EdgeS000G007082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G007082P02LogArgument q11EdgeS000G007082P02LogK q11EdgeS000G007082P02LogDown q11EdgeS000G007082P02LogUp q11EdgeS000G007082P02LogY q11EdgeS000G007082P02LogH0 q11EdgeS000G007082P02LogP6 q11EdgeS000G007082P02LogPositive
    q11EdgeS000G007082P02LogDown_exact q11EdgeS000G007082P02LogUp_exact q11EdgeS000G007082P02LogY_exact q11EdgeS000G007082P02LogH0_exact q11EdgeS000G007082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P02LogDown = N3.frac (998964569691) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G007082P02LogUp = N3.frac (249741142423) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G007082P02LogY = N3.frac (-100547058085) (2098476197467) := rfl
  have hBridge7 : q11EdgeS000G007082P02LogH0 = N3.frac (1148434918620408413537889832044946429913614869624462116461259101450528225825569642588475419996130420208670564625822719955775132) (1147555527871012717325929595086515237197526020379780242439861889313379946895238745853605855205411919565763886466604201632238157) := rfl
  have hBridge8 : q11EdgeS000G007082P02LogP6 = N3.frac (1067658634549499322691072823553548948860676643024590177152883793576106294262240190708158282289734692940893302850791936812343994140625) (7292032064676639068588376425155967272804622462335902851958779840720960384169025112795841243906506849889512059222169343442796635708406475977905194961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (998964569691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998964569690 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G007082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2098476197467 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2098476197466 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100547058085 : Int) * 1 < (0 : Int) * 2098476197467 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100547058084 rfl
  have hBridge16 : q11EdgeS000G007082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G007082P02LogY) = N3.frac (100547058085) (2098476197467) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100547058085) (2098476197467))
  have hInt18 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1147555527871012717325929595086515237197526020379780242439861889313379946895238745853605855205411919565763886466604201632238157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2408117960508998705108515685178109501842219956826350390368296751910991994486130996006000828082019393169761458309591087525344482461904148319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100547058085 : Int) * (1148434918620408413537889832044946429913614869624462116461259101450528225825569642588475419996130420208670564625822719955775132 : Int) * (2408117960508998705108515685178109501842219956826350390368296751910991994486130996006000828082019393169761458309591087525344482461904148319 : Int) = (-115471752469368452822416909290954123019237615828450494560712253525781169276015547931556127805945695835956657082062343314306010828402542220 : Int) * 2098476197467 * 1147555527871012717325929595086515237197526020379780242439861889313379946895238745853605855205411919565763886466604201632238157 := rfl
  have hBridge22 : (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogH0) = N3.frac (-115471752469368452822416909290954123019237615828450494560712253525781169276015547931556127805945695835956657082062343314306010828402542220) (2408117960508998705108515685178109501842219956826350390368296751910991994486130996006000828082019393169761458309591087525344482461904148319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2408117960508998705108515685178109501842219956826350390368296751910991994486130996006000828082019393169761458309591087525344482461904148319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2408117960508998705108515685178109501842219956826350390368296751910991994486130996006000828082019393169761458309591087525344482461904148319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-115471752469368452822416909290954123019237615828450494560712253525781169276015547931556127805945695835956657082062343314306010828402542220 : Int) * (2408117960508998705108515685178109501842219956826350390368296751910991994486130996006000828082019393169761458309591087525344482461904148319 : Int) = (-230943504938736905644833818581908246038475231656900989121424507051562338552031095863112255611891391671913314164124686628612021656805084440 : Int) * 1 * 2408117960508998705108515685178109501842219956826350390368296751910991994486130996006000828082019393169761458309591087525344482461904148319 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogH0)) = N3.frac (-230943504938736905644833818581908246038475231656900989121424507051562338552031095863112255611891391671913314164124686628612021656805084440) (2408117960508998705108515685178109501842219956826350390368296751910991994486130996006000828082019393169761458309591087525344482461904148319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7292032064676639068588376425155967272804622462335902851958779840720960384169025112795841243906506849889512059222169343442796635708406475977905194961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15302155718890070561596948764096521125039342385183179843250780952781136870775363323304247698604333778814931835120578833574579854533557251516112173829984569363787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100547058085 : Int) * (1067658634549499322691072823553548948860676643024590177152883793576106294262240190708158282289734692940893302850791936812343994140625 : Int) * (15302155718890070561596948764096521125039342385183179843250780952781136870775363323304247698604333778814931835120578833574579854533557251516112173829984569363787 : Int) = (107349934743000296206287457700803642268985148998596278625511446717951909437319566677354668092759780970367638393526072958920401323858321533203125 : Int) * 2098476197467 * 7292032064676639068588376425155967272804622462335902851958779840720960384169025112795841243906506849889512059222169343442796635708406475977905194961 := rfl
  have hBridge32 : ((-q11EdgeS000G007082P02LogY) * q11EdgeS000G007082P02LogP6) = N3.frac (107349934743000296206287457700803642268985148998596278625511446717951909437319566677354668092759780970367638393526072958920401323858321533203125) (15302155718890070561596948764096521125039342385183179843250780952781136870775363323304247698604333778814931835120578833574579854533557251516112173829984569363787) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2098476197467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100547058085 : Int) * (-100547058085 : Int) * (4403602351335559577216089 : Int) = (10109710889548363867225 : Int) * 2098476197467 * 2098476197467 := rfl
  have hBridge37 : (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) = N3.frac (10109710889548363867225) (4403602351335559577216089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G007082P02LogY ^ 2) = (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogY) := pow_two q11EdgeS000G007082P02LogY
  have hBridge39 : (q11EdgeS000G007082P02LogY ^ 2) = N3.frac (10109710889548363867225) (4403602351335559577216089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4403602351335559577216089 - (10109710889548363867225 : Int) * 1) * (4403602351335559577216089 : Int) = (4393492640446011213348864 : Int) * 1 * 4403602351335559577216089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G007082P02LogY ^ 2)) = N3.frac (4393492640446011213348864) (4403602351335559577216089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15302155718890070561596948764096521125039342385183179843250780952781136870775363323304247698604333778814931835120578833574579854533557251516112173829984569363787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4403602351335559577216089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15267025305659659564383267443305152795227491742474947256784777864136081842024479363031686785544302609857311173974069438632441715777590479147370483652350403674112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4393492640446011213348864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (107349934743000296206287457700803642268985148998596278625511446717951909437319566677354668092759780970367638393526072958920401323858321533203125 : Int) * 4403602351335559577216089 * (15267025305659659564383267443305152795227491742474947256784777864136081842024479363031686785544302609857311173974069438632441715777590479147370483652350403674112 : Int) = (107349934743000296206287457700803642268985148998596278625511446717951909437319566677354668092759780970367638393526072958920401323858321533203125 : Int) * 15302155718890070561596948764096521125039342385183179843250780952781136870775363323304247698604333778814931835120578833574579854533557251516112173829984569363787 * (4393492640446011213348864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G007082P02LogY) * q11EdgeS000G007082P02LogP6) / ((1 : Rat) - (q11EdgeS000G007082P02LogY ^ 2))) = N3.frac (107349934743000296206287457700803642268985148998596278625511446717951909437319566677354668092759780970367638393526072958920401323858321533203125) (15267025305659659564383267443305152795227491742474947256784777864136081842024479363031686785544302609857311173974069438632441715777590479147370483652350403674112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15267025305659659564383267443305152795227491742474947256784777864136081842024479363031686785544302609857311173974069438632441715777590479147370483652350403674112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7633512652829829782191633721652576397613745871237473628392388932068040921012239681515843392772151304928655586987034719316220857888795239573685241826175201837056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (107349934743000296206287457700803642268985148998596278625511446717951909437319566677354668092759780970367638393526072958920401323858321533203125 : Int) * (7633512652829829782191633721652576397613745871237473628392388932068040921012239681515843392772151304928655586987034719316220857888795239573685241826175201837056 : Int) = (107349934743000296206287457700803642268985148998596278625511446717951909437319566677354668092759780970367638393526072958920401323858321533203125 : Int) * 1 * 15267025305659659564383267443305152795227491742474947256784777864136081842024479363031686785544302609857311173974069438632441715777590479147370483652350403674112 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G007082P02LogY) * q11EdgeS000G007082P02LogP6) / ((1 : Rat) - (q11EdgeS000G007082P02LogY ^ 2)))) = N3.frac (107349934743000296206287457700803642268985148998596278625511446717951909437319566677354668092759780970367638393526072958920401323858321533203125) (7633512652829829782191633721652576397613745871237473628392388932068040921012239681515843392772151304928655586987034719316220857888795239573685241826175201837056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G007082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G007082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G007082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G007082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((249741142423 : Int) * 1099511627776 - (998964569691 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G007082P02LogUp - q11EdgeS000G007082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998964569691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (998964569691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (998964569691 : Int) = (1 : Int) * 1099511627776 * (998964569691 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G007082P02LogUp - q11EdgeS000G007082P02LogDown) / q11EdgeS000G007082P02LogDown) = N3.frac (1) (998964569691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2408117960508998705108515685178109501842219956826350390368296751910991994486130996006000828082019393169761458309591087525344482461904148319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7633512652829829782191633721652576397613745871237473628392388932068040921012239681515843392772151304928655586987034719316220857888795239573685241826175201837056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (53434588569808808475341436051568034783296221098662315398746722524476286447085677770610903749405059134500589108909243035213546005221566677015796692783226412859392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-230943504938736905644833818581908246038475231656900989121424507051562338552031095863112255611891391671913314164124686628612021656805084440 : Int) * 7633512652829829782191633721652576397613745871237473628392388932068040921012239681515843392772151304928655586987034719316220857888795239573685241826175201837056 - (107349934743000296206287457700803642268985148998596278625511446717951909437319566677354668092759780970367638393526072958920401323858321533203125 : Int) * 2408117960508998705108515685178109501842219956826350390368296751910991994486130996006000828082019393169761458309591087525344482461904148319) * (53434588569808808475341436051568034783296221098662315398746722524476286447085677770610903749405059134500589108909243035213546005221566677015796692783226412859392 : Int) = (-5124487824783574684276397993144373982322144456448582357650667592408125581996227470696004641443458060158045191054449603131726479751798931449155384881642018775795 : Int) * 2408117960508998705108515685178109501842219956826350390368296751910991994486130996006000828082019393169761458309591087525344482461904148319 * 7633512652829829782191633721652576397613745871237473628392388932068040921012239681515843392772151304928655586987034719316220857888795239573685241826175201837056 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P02LogY) * q11EdgeS000G007082P02LogP6) / ((1 : Rat) - (q11EdgeS000G007082P02LogY ^ 2))))) = N3.frac (-5124487824783574684276397993144373982322144456448582357650667592408125581996227470696004641443458060158045191054449603131726479751798931449155384881642018775795) (53434588569808808475341436051568034783296221098662315398746722524476286447085677770610903749405059134500589108909243035213546005221566677015796692783226412859392) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G007082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (53434588569808808475341436051568034783296221098662315398746722524476286447085677770610903749405059134500589108909243035213546005221566677015796692783226412859392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (25479597363380817639990537668022172347686873006182820987103806745756285880606497655206157564833192412615103296713468091589711191759856546886347147361386496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5124487824783574684276397993144373982322144456448582357650667592408125581996227470696004641443458060158045191054449603131726479751798931449155384881642018775795 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 53434588569808808475341436051568034783296221098662315398746722524476286447085677770610903749405059134500589108909243035213546005221566677015796692783226412859392) * (25479597363380817639990537668022172347686873006182820987103806745756285880606497655206157564833192412615103296713468091589711191759856546886347147361386496000000000000000000000 : Int) = (32878675936843746778484822946529086419714924369553962305396887146595033087400494194252153327563949237640307159791035149177563928763957973665663768022828589748740011187247506289 : Int) * 53434588569808808475341436051568034783296221098662315398746722524476286447085677770610903749405059134500589108909243035213546005221566677015796692783226412859392 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P02LogY) * q11EdgeS000G007082P02LogP6) / ((1 : Rat) - (q11EdgeS000G007082P02LogY ^ 2))))) + ((q11EdgeS000G007082P02LogK : Rat) * L2.lo)) = N3.frac (32878675936843746778484822946529086419714924369553962305396887146595033087400494194252153327563949237640307159791035149177563928763957973665663768022828589748740011187247506289) (25479597363380817639990537668022172347686873006182820987103806745756285880606497655206157564833192412615103296713468091589711191759856546886347147361386496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2408117960508998705108515685178109501842219956826350390368296751910991994486130996006000828082019393169761458309591087525344482461904148319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7633512652829829782191633721652576397613745871237473628392388932068040921012239681515843392772151304928655586987034719316220857888795239573685241826175201837056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5937176507756534275037937339063114975921802344295812822082969169386254049676186418956767083267228792722287678767693670579282889469062964112866299198136268095488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-230943504938736905644833818581908246038475231656900989121424507051562338552031095863112255611891391671913314164124686628612021656805084440 : Int) * 7633512652829829782191633721652576397613745871237473628392388932068040921012239681515843392772151304928655586987034719316220857888795239573685241826175201837056 + (107349934743000296206287457700803642268985148998596278625511446717951909437319566677354668092759780970367638393526072958920401323858321533203125 : Int) * 2408117960508998705108515685178109501842219956826350390368296751910991994486130996006000828082019393169761458309591087525344482461904148319) * (5937176507756534275037937339063114975921802344295812822082969169386254049676186418956767083267228792722287678767693670579282889469062964112866299198136268095488 : Int) = (-569387536087063686819701287904469677144192960577510065762064623562247202759552602152141390996613841910299099157501779776087663376308611840392983429460061548005 : Int) * 2408117960508998705108515685178109501842219956826350390368296751910991994486130996006000828082019393169761458309591087525344482461904148319 * 7633512652829829782191633721652576397613745871237473628392388932068040921012239681515843392772151304928655586987034719316220857888795239573685241826175201837056 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P02LogY) * q11EdgeS000G007082P02LogP6) / ((1 : Rat) - (q11EdgeS000G007082P02LogY ^ 2))))) = N3.frac (-569387536087063686819701287904469677144192960577510065762064623562247202759552602152141390996613841910299099157501779776087663376308611840392983429460061548005) (5937176507756534275037937339063114975921802344295812822082969169386254049676186418956767083267228792722287678767693670579282889469062964112866299198136268095488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5937176507756534275037937339063114975921802344295812822082969169386254049676186418956767083267228792722287678767693670579282889469062964112866299198136268095488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998964569691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (53434588569808808475341436051568034783296221098662315398746722524476286447085677770610903749405059134500589108909243035213546005221566677015796692783226412859392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-569387536087063686819701287904469677144192960577510065762064623562247202759552602152141390996613841910299099157501779776087663376308611840392983429460061548005 : Int) * 998964569691 + (1 : Int) * 5937176507756534275037937339063114975921802344295812822082969169386254049676186418956767083267228792722287678767693670579282889469062964112866299198136268095488) * (53434588569808808475341436051568034783296221098662315398746722524476286447085677770610903749405059134500589108909243035213546005221566677015796692783226412859392 : Int) = (-5124487824730083207667496026458414159192091975806622678011075087601978784556412440651608868301344251432116840396884014806453494467627332834914052601974682737933 : Int) * 5937176507756534275037937339063114975921802344295812822082969169386254049676186418956767083267228792722287678767693670579282889469062964112866299198136268095488 * 998964569691 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P02LogY) * q11EdgeS000G007082P02LogP6) / ((1 : Rat) - (q11EdgeS000G007082P02LogY ^ 2))))) + ((q11EdgeS000G007082P02LogUp - q11EdgeS000G007082P02LogDown) / q11EdgeS000G007082P02LogDown)) = N3.frac (-5124487824730083207667496026458414159192091975806622678011075087601978784556412440651608868301344251432116840396884014806453494467627332834914052601974682737933) (53434588569808808475341436051568034783296221098662315398746722524476286447085677770610903749405059134500589108909243035213546005221566677015796692783226412859392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G007082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (53434588569808808475341436051568034783296221098662315398746722524476286447085677770610903749405059134500589108909243035213546005221566677015796692783226412859392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (25479597363380817639990537668022172347686873006182820987103806745756285880606497655206157564833192412615103296713468091589711191759856546886347147361386496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5124487824730083207667496026458414159192091975806622678011075087601978784556412440651608868301344251432116840396884014806453494467627332834914052601974682737933 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 53434588569808808475341436051568034783296221098662315398746722524476286447085677770610903749405059134500589108909243035213546005221566677015796692783226412859392) * (25479597363380817639990537668022172347686873006182820987103806745756285880606497655206157564833192412615103296713468091589711191759856546886347147361386496000000000000000000000 : Int) = (32878675936869253502230059888737175027541507923223460629412592706804055336735453450945682621595228403035638617957336736565733295363036192452222121585236307163545229590856998031 : Int) * 53434588569808808475341436051568034783296221098662315398746722524476286447085677770610903749405059134500589108909243035213546005221566677015796692783226412859392 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P02LogY) * q11EdgeS000G007082P02LogP6) / ((1 : Rat) - (q11EdgeS000G007082P02LogY ^ 2))))) + ((q11EdgeS000G007082P02LogUp - q11EdgeS000G007082P02LogDown) / q11EdgeS000G007082P02LogDown)) + ((q11EdgeS000G007082P02LogK : Rat) * L2.hi)) = N3.frac (32878675936869253502230059888737175027541507923223460629412592706804055336735453450945682621595228403035638617957336736565733295363036192452222121585236307163545229590856998031) (25479597363380817639990537668022172347686873006182820987103806745756285880606497655206157564833192412615103296713468091589711191759856546886347147361386496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (25479597363380817639990537668022172347686873006182820987103806745756285880606497655206157564833192412615103296713468091589711191759856546886347147361386496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418801324953 : Int) * 25479597363380817639990537668022172347686873006182820987103806745756285880606497655206157564833192412615103296713468091589711191759856546886347147361386496000000000000000000000 ≤ (32878675936843746778484822946529086419714924369553962305396887146595033087400494194252153327563949237640307159791035149177563928763957973665663768022828589748740011187247506289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5000321055554371076639432791478425511371092027380679246999148371551007521638536833555361561833145454441574137083708042064014786027811795638821406545601857510955972815187083264 rfl
  have hInt115 : (32878675936843746778484822946529086419714924369553962305396887146595033087400494194252153327563949237640307159791035149177563928763957973665663768022828589748740011187247506289 : Int) * 1099511627776 < ((1418801324953 : Int)+1) * 25479597363380817639990537668022172347686873006182820987103806745756285880606497655206157564833192412615103296713468091589711191759856546886347147361386496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20479276307826446563351104876543746836315780978802141740104658374205278358967960821650796003000046958173529159629760049525696405732044751247525740815784638489044027184812916735 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P02LogY) * q11EdgeS000G007082P02LogP6) / ((1 : Rat) - (q11EdgeS000G007082P02LogY ^ 2))))) + ((q11EdgeS000G007082P02LogK : Rat) * L2.lo))) = N3.frac (1418801324953) 1099511627776 := root129_rdn_cert (1418801324953 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (25479597363380817639990537668022172347686873006182820987103806745756285880606497655206157564833192412615103296713468091589711191759856546886347147361386496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418801324955 : Int)-1) * 25479597363380817639990537668022172347686873006182820987103806745756285880606497655206157564833192412615103296713468091589711191759856546886347147361386496000000000000000000000 < (32878675936869253502230059888737175027541507923223460629412592706804055336735453450945682621595228403035638617957336736565733295363036192452222121585236307163545229590856998031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7565663036531774890673240028504829783704979181010151754451369793476707430773456825021080200295575161316377299269052584605681113423394082965912035721323650442820391905636909055 rfl
  have hInt119 : (32878675936869253502230059888737175027541507923223460629412592706804055336735453450945682621595228403035638617957336736565733295363036192452222121585236307163545229590856998031 : Int) * 1099511627776 ≤ (1418801324955 : Int) * 25479597363380817639990537668022172347686873006182820987103806745756285880606497655206157564833192412615103296713468091589711191759856546886347147361386496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17913934326849042749317297639517342563981893825172669232652436952279578449833040830185077364537617251298725997444415506984030078336462463920435111640062845557179608094363090944 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P02LogY) * q11EdgeS000G007082P02LogP6) / ((1 : Rat) - (q11EdgeS000G007082P02LogY ^ 2))))) + ((q11EdgeS000G007082P02LogUp - q11EdgeS000G007082P02LogDown) / q11EdgeS000G007082P02LogDown)) + ((q11EdgeS000G007082P02LogK : Rat) * L2.hi))) = N3.frac (1418801324955) 1099511627776 := root129_rup_cert (1418801324955 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G007082P02LogPositive.lo = N3.frac (1418801324953) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G007082P02LogPositive.hi = N3.frac (1418801324955) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418801324953 : Int) * 1099511627776 = (1418801324953 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P02LogY) * q11EdgeS000G007082P02LogP6) / ((1 : Rat) - (q11EdgeS000G007082P02LogY ^ 2))))) + ((q11EdgeS000G007082P02LogK : Rat) * L2.lo))) = q11EdgeS000G007082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418801324955 : Int) * 1099511627776 = (1418801324955 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G007082P02LogY * q11EdgeS000G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P02LogY) * q11EdgeS000G007082P02LogP6) / ((1 : Rat) - (q11EdgeS000G007082P02LogY ^ 2))))) + ((q11EdgeS000G007082P02LogUp - q11EdgeS000G007082P02LogDown) / q11EdgeS000G007082P02LogDown)) + ((q11EdgeS000G007082P02LogK : Rat) * L2.hi))) = q11EdgeS000G007082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G007082P02LogValue : QI := ⟨((1418801324953 : Rat) / 1099511627776), ((1418801324955 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082P02LogValue_exact : logI q11EdgeS000G007082P02LogArgument = q11EdgeS000G007082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G007082P02LogArgument q11EdgeS000G007082P02LogK q11EdgeS000G007082P02LogPositive q11EdgeS000G007082P02LogValue q11EdgeS000G007082P02LogK_exact q11EdgeS000G007082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P02LogArgument = N3.frac (90861311451931795148477312261783019596425561) (25001654585010863733774739594080414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001654585010863733774739594080414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001654585010863733774739594080414024999999 rfl
  have hInt7 : (0 : Int) * 25001654585010863733774739594080414025000000 < (90861311451931795148477312261783019596425561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90861311451931795148477312261783019596425560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G007082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082P02LogPositive.lo = N3.frac (1418801324953) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G007082P02LogPositive.hi = N3.frac (1418801324955) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G007082P02LogValue.lo = N3.frac (1418801324953) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G007082P02LogValue.hi = N3.frac (1418801324955) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1418801324953 : Int) * 1099511627776 = (1418801324953 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G007082P02LogPositive.lo = q11EdgeS000G007082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1418801324955 : Int) * 1099511627776 = (1418801324955 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G007082P02LogPositive.hi = q11EdgeS000G007082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G007082P02AtanMagnitude : Rat := ((9531892420662555781669 : Rat) / 65866021950000000000)
def q11EdgeS000G007082P02AtanReduced : Rat := ((65866021950000000000 : Rat) / 9531892420662555781669)
def q11EdgeS000G007082P02AtanRatio : Rat := ((65866021950000000000 : Rat) / 9531892420662555781669)
def q11EdgeS000G007082P02AtanDown : Rat := ((3798849893 : Rat) / 549755813888)
def q11EdgeS000G007082P02AtanUp : Rat := ((7597699787 : Rat) / 1099511627776)
def q11EdgeS000G007082P02AtanIndex : Nat := 0
theorem q11EdgeS000G007082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G007082P02AtanArgument = q11EdgeS000G007082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G007082P02AtanArgument = N3.frac (9531892420662555781669) (65866021950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt5 : (0 : Int) * 65866021950000000000 ≤ (9531892420662555781669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531892420662555781669 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G007082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G007082P02AtanMagnitude = N3.frac (9531892420662555781669) (65866021950000000000) := rfl
  have hInt8 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9531892420662555781669 : Int) * 65866021950000000000 = (9531892420662555781669 : Int) * 65866021950000000000 := rfl
  have hBridge11 : q11EdgeS000G007082P02AtanArgument = q11EdgeS000G007082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G007082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G007082P02AtanMagnitude = q11EdgeS000G007082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G007082P02AtanMagnitude = N3.frac (9531892420662555781669) (65866021950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt5 : (1 : Int) * 65866021950000000000 < (9531892420662555781669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9466026398712555781668 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G007082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9531892420662555781669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9531892420662555781669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 65866021950000000000 * (9531892420662555781669 : Int) = (65866021950000000000 : Int) * 1 * (9531892420662555781669 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G007082P02AtanMagnitude) = N3.frac (65866021950000000000) (9531892420662555781669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G007082P02AtanReduced = N3.frac (65866021950000000000) (9531892420662555781669) := rfl
  have hInt14 : (9531892420662555781669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9531892420662555781669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (65866021950000000000 : Int) * 9531892420662555781669 = (65866021950000000000 : Int) * 9531892420662555781669 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G007082P02AtanMagnitude) = q11EdgeS000G007082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G007082P02AtanIndex_exact : atIdx q11EdgeS000G007082P02AtanReduced = q11EdgeS000G007082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G007082P02AtanReduced = N3.frac (65866021950000000000) (9531892420662555781669) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9531892420662555781669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9531892420662555781668 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (65866021950000000000 : Int) * 8 < (1 : Int) * 9531892420662555781669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9004964245062555781668 rfl
  have hBridge13 : q11EdgeS000G007082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G007082P02AtanIndex]
theorem q11EdgeS000G007082P02AtanRatio_exact : (q11EdgeS000G007082P02AtanReduced - (q11EdgeS000G007082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G007082P02AtanReduced * ((q11EdgeS000G007082P02AtanIndex : Rat) / 4)) = q11EdgeS000G007082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G007082P02AtanReduced = N3.frac (65866021950000000000) (9531892420662555781669) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G007082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G007082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G007082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G007082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9531892420662555781669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9531892420662555781669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((65866021950000000000 : Int) * 1 - (0 : Int) * 9531892420662555781669) * (9531892420662555781669 : Int) = (65866021950000000000 : Int) * 9531892420662555781669 * 1 := rfl
  have hBridge16 : (q11EdgeS000G007082P02AtanReduced - ((q11EdgeS000G007082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (65866021950000000000) (9531892420662555781669) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9531892420662555781669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65866021950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9531892420662555781669 * 1 := rfl
  have hBridge22 : (q11EdgeS000G007082P02AtanReduced * ((q11EdgeS000G007082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G007082P02AtanReduced * ((q11EdgeS000G007082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9531892420662555781669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9531892420662555781669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (65866021950000000000 : Int) * 1 * (9531892420662555781669 : Int) = (65866021950000000000 : Int) * 9531892420662555781669 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082P02AtanReduced - ((q11EdgeS000G007082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082P02AtanReduced * ((q11EdgeS000G007082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (65866021950000000000) (9531892420662555781669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G007082P02AtanRatio = N3.frac (65866021950000000000) (9531892420662555781669) := rfl
  have hInt35 : (9531892420662555781669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9531892420662555781669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (65866021950000000000 : Int) * 9531892420662555781669 = (65866021950000000000 : Int) * 9531892420662555781669 := rfl
  have hBridge38 : ((q11EdgeS000G007082P02AtanReduced - ((q11EdgeS000G007082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082P02AtanReduced * ((q11EdgeS000G007082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G007082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G007082P02AtanDown_exact : rdn q11EdgeS000G007082P02AtanRatio = q11EdgeS000G007082P02AtanDown := by
  have hBridge1 : q11EdgeS000G007082P02AtanRatio = N3.frac (65866021950000000000) (9531892420662555781669) := rfl
  have hInt2 : 0 < (9531892420662555781669 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7597699786 : Int) * 9531892420662555781669 ≤ (65866021950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4731323642600375977166 rfl
  have hInt4 : (65866021950000000000 : Int) * 1099511627776 < ((7597699786 : Int)+1) * 9531892420662555781669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4800568778062179804502 rfl
  have hBridge5 : (rdn q11EdgeS000G007082P02AtanRatio) = N3.frac (7597699786) 1099511627776 := root129_rdn_cert (7597699786 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082P02AtanDown = N3.frac (3798849893) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7597699786 : Int) * 549755813888 = (3798849893 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G007082P02AtanRatio) = q11EdgeS000G007082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G007082P02AtanUp_exact : rup q11EdgeS000G007082P02AtanRatio = q11EdgeS000G007082P02AtanUp := by
  have hBridge1 : q11EdgeS000G007082P02AtanRatio = N3.frac (65866021950000000000) (9531892420662555781669) := rfl
  have hInt2 : 0 < (9531892420662555781669 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7597699787 : Int)-1) * 9531892420662555781669 < (65866021950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4731323642600375977165 rfl
  have hInt4 : (65866021950000000000 : Int) * 1099511627776 ≤ (7597699787 : Int) * 9531892420662555781669 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4800568778062179804503 rfl
  have hBridge5 : (rup q11EdgeS000G007082P02AtanRatio) = N3.frac (7597699787) 1099511627776 := root129_rup_cert (7597699787 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082P02AtanUp = N3.frac (7597699787) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7597699787 : Int) * 1099511627776 = (7597699787 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G007082P02AtanRatio) = q11EdgeS000G007082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G007082P02AtanH0 : Rat := ((8737649824432264899331332439534715099826887114157655061492574119287975330718709105658405095599079626486367082568917130077 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G007082P02AtanH1 : Rat := ((9636696675444102973783605706177014981860269795795782552989811642643332397064588835012589422031067 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G007082P02AtanH2 : Rat := ((19130988385105755301478213450913665847357248208908647042459584108808993837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G007082P02AtanH3 : Rat := ((9042705552379210615902665744249477619392453300815 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G007082P02AtanH4 : Rat := ((3324416122595644315438943 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G007082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082P02AtanP1 : Rat := ((14431260509546111449 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G007082P02AtanP2 : Rat := ((208261279894385092256231172796728879601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G007082P02AtanP3 : Rat := ((3005472784207369142049387842852237649620717967808048651849 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G007082P02AtanP4 : Rat := ((43372760703247408263556092782820673139677465832781750391599152334264753919201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G007082P02AtanP5 : Rat := ((625923608726767752125238006815365085631829093785284712300768565846462641293205425245752287032249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G007082P02AtanP6 : Rat := ((9032866656611195281384732252180037572067829416959243860874946663760743317946531767934576248480546765720986411118801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G007082P02AtanH6_exact : hsum (-q11EdgeS000G007082P02AtanDown ^ 2) 6 0 = q11EdgeS000G007082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G007082P02AtanDown = N3.frac (3798849893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3798849893 : Int) * (3798849893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14431260509546111449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P02AtanDown ^ 2) = (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) := pow_two q11EdgeS000G007082P02AtanDown
  have hBridge8 : (q11EdgeS000G007082P02AtanDown ^ 2) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P02AtanDown ^ 2)) = N3.frac (-14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G007082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G007082P02AtanH5_exact : hsum (-q11EdgeS000G007082P02AtanDown ^ 2) 5 1 = q11EdgeS000G007082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G007082P02AtanDown = N3.frac (3798849893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3798849893 : Int) * (3798849893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14431260509546111449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P02AtanDown ^ 2) = (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) := pow_two q11EdgeS000G007082P02AtanDown
  have hBridge8 : (q11EdgeS000G007082P02AtanDown ^ 2) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P02AtanDown ^ 2)) = N3.frac (-14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14431260509546111449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P02AtanDown ^ 2)) * q11EdgeS000G007082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082P02AtanDown ^ 2)) * q11EdgeS000G007082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082P02AtanDown ^ 2)) * q11EdgeS000G007082P02AtanH6)) = q11EdgeS000G007082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P02AtanDown ^ 2) 5 0 q11EdgeS000G007082P02AtanH6 q11EdgeS000G007082P02AtanH5 q11EdgeS000G007082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3d3c825c226cb5c8 : q11EdgeS000G007082P02AtanH4 = N3.frac (3324416122595644315438943) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G007082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P02AtanH4_exact : hsum (-q11EdgeS000G007082P02AtanDown ^ 2) 4 2 = q11EdgeS000G007082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G007082P02AtanDown = N3.frac (3798849893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3798849893 : Int) * (3798849893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14431260509546111449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P02AtanDown ^ 2) = (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) := pow_two q11EdgeS000G007082P02AtanDown
  have hBridge8 : (q11EdgeS000G007082P02AtanDown ^ 2) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P02AtanDown ^ 2)) = N3.frac (-14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P02AtanH4 = N3.frac (3324416122595644315438943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3d3c825c226cb5c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14431260509546111449 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-14431260509546111449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P02AtanDown ^ 2)) * q11EdgeS000G007082P02AtanH5) = N3.frac (-14431260509546111449) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-14431260509546111449 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324416122595644315438943 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082P02AtanDown ^ 2)) * q11EdgeS000G007082P02AtanH5)) = N3.frac (3324416122595644315438943) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324416122595644315438943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324416122595644315438943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082P02AtanDown ^ 2)) * q11EdgeS000G007082P02AtanH5)) = q11EdgeS000G007082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P02AtanDown ^ 2) 4 1 q11EdgeS000G007082P02AtanH5 q11EdgeS000G007082P02AtanH4 q11EdgeS000G007082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d1b0805e3b519b47 : q11EdgeS000G007082P02AtanH3 = N3.frac (9042705552379210615902665744249477619392453300815) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G007082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P02AtanH3_exact : hsum (-q11EdgeS000G007082P02AtanDown ^ 2) 3 3 = q11EdgeS000G007082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G007082P02AtanDown = N3.frac (3798849893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3798849893 : Int) * (3798849893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14431260509546111449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P02AtanDown ^ 2) = (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) := pow_two q11EdgeS000G007082P02AtanDown
  have hBridge8 : (q11EdgeS000G007082P02AtanDown ^ 2) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P02AtanDown ^ 2)) = N3.frac (-14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P02AtanH3 = N3.frac (9042705552379210615902665744249477619392453300815) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d1b0805e3b519b47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P02AtanH4 = N3.frac (3324416122595644315438943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3d3c825c226cb5c8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14431260509546111449 : Int) * (3324416122595644315438943 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-47975515107312926090594026074794961232758407 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P02AtanDown ^ 2)) * q11EdgeS000G007082P02AtanH4) = N3.frac (-47975515107312926090594026074794961232758407) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-47975515107312926090594026074794961232758407 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042705552379210615902665744249477619392453300815 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082P02AtanDown ^ 2)) * q11EdgeS000G007082P02AtanH4)) = N3.frac (9042705552379210615902665744249477619392453300815) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042705552379210615902665744249477619392453300815 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042705552379210615902665744249477619392453300815 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082P02AtanDown ^ 2)) * q11EdgeS000G007082P02AtanH4)) = q11EdgeS000G007082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P02AtanDown ^ 2) 3 2 q11EdgeS000G007082P02AtanH4 q11EdgeS000G007082P02AtanH3 q11EdgeS000G007082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8d29865e77d27089 : q11EdgeS000G007082P02AtanH2 = N3.frac (19130988385105755301478213450913665847357248208908647042459584108808993837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G007082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P02AtanH2_exact : hsum (-q11EdgeS000G007082P02AtanDown ^ 2) 2 4 = q11EdgeS000G007082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G007082P02AtanDown = N3.frac (3798849893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3798849893 : Int) * (3798849893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14431260509546111449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P02AtanDown ^ 2) = (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) := pow_two q11EdgeS000G007082P02AtanDown
  have hBridge8 : (q11EdgeS000G007082P02AtanDown ^ 2) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P02AtanDown ^ 2)) = N3.frac (-14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P02AtanH2 = N3.frac (19130988385105755301478213450913665847357248208908647042459584108808993837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8d29865e77d27089
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P02AtanH3 = N3.frac (9042705552379210615902665744249477619392453300815) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d1b0805e3b519b47
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14431260509546111449 : Int) * (9042705552379210615902665744249477619392453300815 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-130497639537503458185959863649741367445172389532897690186607912530935 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P02AtanDown ^ 2)) * q11EdgeS000G007082P02AtanH3) = N3.frac (-130497639537503458185959863649741367445172389532897690186607912530935) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-130497639537503458185959863649741367445172389532897690186607912530935 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19130988385105755301478213450913665847357248208908647042459584108808993837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082P02AtanDown ^ 2)) * q11EdgeS000G007082P02AtanH3)) = N3.frac (19130988385105755301478213450913665847357248208908647042459584108808993837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19130988385105755301478213450913665847357248208908647042459584108808993837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19130988385105755301478213450913665847357248208908647042459584108808993837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082P02AtanDown ^ 2)) * q11EdgeS000G007082P02AtanH3)) = q11EdgeS000G007082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P02AtanDown ^ 2) 2 3 q11EdgeS000G007082P02AtanH3 q11EdgeS000G007082P02AtanH2 q11EdgeS000G007082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_21577e99e8436860 : q11EdgeS000G007082P02AtanH1 = N3.frac (9636696675444102973783605706177014981860269795795782552989811642643332397064588835012589422031067) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G007082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P02AtanH1_exact : hsum (-q11EdgeS000G007082P02AtanDown ^ 2) 1 5 = q11EdgeS000G007082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G007082P02AtanDown = N3.frac (3798849893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3798849893 : Int) * (3798849893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14431260509546111449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P02AtanDown ^ 2) = (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) := pow_two q11EdgeS000G007082P02AtanDown
  have hBridge8 : (q11EdgeS000G007082P02AtanDown ^ 2) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P02AtanDown ^ 2)) = N3.frac (-14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P02AtanH1 = N3.frac (9636696675444102973783605706177014981860269795795782552989811642643332397064588835012589422031067) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_21577e99e8436860
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P02AtanH2 = N3.frac (19130988385105755301478213450913665847357248208908647042459584108808993837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8d29865e77d27089
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14431260509546111449 : Int) * (19130988385105755301478213450913665847357248208908647042459584108808993837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-276084277190562022058632205143972694900998430521936419692486398323006359785521536321556139813 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P02AtanDown ^ 2)) * q11EdgeS000G007082P02AtanH2) = N3.frac (-276084277190562022058632205143972694900998430521936419692486398323006359785521536321556139813) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-276084277190562022058632205143972694900998430521936419692486398323006359785521536321556139813 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636696675444102973783605706177014981860269795795782552989811642643332397064588835012589422031067 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082P02AtanDown ^ 2)) * q11EdgeS000G007082P02AtanH2)) = N3.frac (9636696675444102973783605706177014981860269795795782552989811642643332397064588835012589422031067) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636696675444102973783605706177014981860269795795782552989811642643332397064588835012589422031067 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636696675444102973783605706177014981860269795795782552989811642643332397064588835012589422031067 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082P02AtanDown ^ 2)) * q11EdgeS000G007082P02AtanH2)) = q11EdgeS000G007082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P02AtanDown ^ 2) 1 4 q11EdgeS000G007082P02AtanH2 q11EdgeS000G007082P02AtanH1 q11EdgeS000G007082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f0ed480277f90186 : q11EdgeS000G007082P02AtanH0 = N3.frac (8737649824432264899331332439534715099826887114157655061492574119287975330718709105658405095599079626486367082568917130077) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G007082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P02AtanH0_exact : hsum (-q11EdgeS000G007082P02AtanDown ^ 2) 0 6 = q11EdgeS000G007082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G007082P02AtanDown = N3.frac (3798849893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3798849893 : Int) * (3798849893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14431260509546111449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P02AtanDown ^ 2) = (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) := pow_two q11EdgeS000G007082P02AtanDown
  have hBridge8 : (q11EdgeS000G007082P02AtanDown ^ 2) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P02AtanDown ^ 2)) = N3.frac (-14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P02AtanH0 = N3.frac (8737649824432264899331332439534715099826887114157655061492574119287975330718709105658405095599079626486367082568917130077) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f0ed480277f90186
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P02AtanH1 = N3.frac (9636696675444102973783605706177014981860269795795782552989811642643332397064588835012589422031067) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_21577e99e8436860
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14431260509546111449 : Int) * (9636696675444102973783605706177014981860269795795782552989811642643332397064588835012589422031067 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-139069680174810783667493073132697587595866460762391591639426037555929328512319528822589084199266018910740561522386083 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P02AtanDown ^ 2)) * q11EdgeS000G007082P02AtanH1) = N3.frac (-139069680174810783667493073132697587595866460762391591639426037555929328512319528822589084199266018910740561522386083) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-139069680174810783667493073132697587595866460762391591639426037555929328512319528822589084199266018910740561522386083 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737649824432264899331332439534715099826887114157655061492574119287975330718709105658405095599079626486367082568917130077 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082P02AtanDown ^ 2)) * q11EdgeS000G007082P02AtanH1)) = N3.frac (8737649824432264899331332439534715099826887114157655061492574119287975330718709105658405095599079626486367082568917130077) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737649824432264899331332439534715099826887114157655061492574119287975330718709105658405095599079626486367082568917130077 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737649824432264899331332439534715099826887114157655061492574119287975330718709105658405095599079626486367082568917130077 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082P02AtanDown ^ 2)) * q11EdgeS000G007082P02AtanH1)) = q11EdgeS000G007082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P02AtanDown ^ 2) 0 5 q11EdgeS000G007082P02AtanH1 q11EdgeS000G007082P02AtanH0 q11EdgeS000G007082P02AtanH1_exact hBridge33
theorem q11EdgeS000G007082P02AtanP0_exact : (q11EdgeS000G007082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G007082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G007082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_de7783a0cea7d002 : q11EdgeS000G007082P02AtanP1 = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G007082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P02AtanP1_exact : (q11EdgeS000G007082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G007082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G007082P02AtanP1 = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_de7783a0cea7d002
  have hBridge2 : q11EdgeS000G007082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082P02AtanDown = N3.frac (3798849893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3798849893 : Int) * (3798849893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14431260509546111449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P02AtanDown ^ 2) = (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) := pow_two q11EdgeS000G007082P02AtanDown
  have hBridge10 : (q11EdgeS000G007082P02AtanDown ^ 2) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14431260509546111449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14431260509546111449 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P02AtanP0 * (q11EdgeS000G007082P02AtanDown ^ 2)) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14431260509546111449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (14431260509546111449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P02AtanP0 * (q11EdgeS000G007082P02AtanDown ^ 2)) = q11EdgeS000G007082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P02AtanDown ^ 2) 0 q11EdgeS000G007082P02AtanP0 q11EdgeS000G007082P02AtanP1 q11EdgeS000G007082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cb9025dbb7f18d4b : q11EdgeS000G007082P02AtanP2 = N3.frac (208261279894385092256231172796728879601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G007082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P02AtanP2_exact : (q11EdgeS000G007082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G007082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G007082P02AtanP2 = N3.frac (208261279894385092256231172796728879601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cb9025dbb7f18d4b
  have hBridge2 : q11EdgeS000G007082P02AtanP1 = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_de7783a0cea7d002
  have hBridge3 : q11EdgeS000G007082P02AtanDown = N3.frac (3798849893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3798849893 : Int) * (3798849893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14431260509546111449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P02AtanDown ^ 2) = (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) := pow_two q11EdgeS000G007082P02AtanDown
  have hBridge10 : (q11EdgeS000G007082P02AtanDown ^ 2) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14431260509546111449 : Int) * (14431260509546111449 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (208261279894385092256231172796728879601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P02AtanP1 * (q11EdgeS000G007082P02AtanDown ^ 2)) = N3.frac (208261279894385092256231172796728879601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (208261279894385092256231172796728879601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (208261279894385092256231172796728879601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P02AtanP1 * (q11EdgeS000G007082P02AtanDown ^ 2)) = q11EdgeS000G007082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P02AtanDown ^ 2) 1 q11EdgeS000G007082P02AtanP1 q11EdgeS000G007082P02AtanP2 q11EdgeS000G007082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0505e3eeaa86611c : q11EdgeS000G007082P02AtanP3 = N3.frac (3005472784207369142049387842852237649620717967808048651849) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G007082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P02AtanP3_exact : (q11EdgeS000G007082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G007082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G007082P02AtanP3 = N3.frac (3005472784207369142049387842852237649620717967808048651849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0505e3eeaa86611c
  have hBridge2 : q11EdgeS000G007082P02AtanP2 = N3.frac (208261279894385092256231172796728879601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cb9025dbb7f18d4b
  have hBridge3 : q11EdgeS000G007082P02AtanDown = N3.frac (3798849893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3798849893 : Int) * (3798849893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14431260509546111449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P02AtanDown ^ 2) = (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) := pow_two q11EdgeS000G007082P02AtanDown
  have hBridge10 : (q11EdgeS000G007082P02AtanDown ^ 2) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (208261279894385092256231172796728879601 : Int) * (14431260509546111449 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3005472784207369142049387842852237649620717967808048651849 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P02AtanP2 * (q11EdgeS000G007082P02AtanDown ^ 2)) = N3.frac (3005472784207369142049387842852237649620717967808048651849) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3005472784207369142049387842852237649620717967808048651849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3005472784207369142049387842852237649620717967808048651849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P02AtanP2 * (q11EdgeS000G007082P02AtanDown ^ 2)) = q11EdgeS000G007082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P02AtanDown ^ 2) 2 q11EdgeS000G007082P02AtanP2 q11EdgeS000G007082P02AtanP3 q11EdgeS000G007082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_695e24f8e0063492 : q11EdgeS000G007082P02AtanP4 = N3.frac (43372760703247408263556092782820673139677465832781750391599152334264753919201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G007082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P02AtanP4_exact : (q11EdgeS000G007082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G007082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G007082P02AtanP4 = N3.frac (43372760703247408263556092782820673139677465832781750391599152334264753919201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_695e24f8e0063492
  have hBridge2 : q11EdgeS000G007082P02AtanP3 = N3.frac (3005472784207369142049387842852237649620717967808048651849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0505e3eeaa86611c
  have hBridge3 : q11EdgeS000G007082P02AtanDown = N3.frac (3798849893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3798849893 : Int) * (3798849893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14431260509546111449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P02AtanDown ^ 2) = (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) := pow_two q11EdgeS000G007082P02AtanDown
  have hBridge10 : (q11EdgeS000G007082P02AtanDown ^ 2) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3005472784207369142049387842852237649620717967808048651849 : Int) * (14431260509546111449 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (43372760703247408263556092782820673139677465832781750391599152334264753919201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P02AtanP3 * (q11EdgeS000G007082P02AtanDown ^ 2)) = N3.frac (43372760703247408263556092782820673139677465832781750391599152334264753919201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43372760703247408263556092782820673139677465832781750391599152334264753919201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (43372760703247408263556092782820673139677465832781750391599152334264753919201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P02AtanP3 * (q11EdgeS000G007082P02AtanDown ^ 2)) = q11EdgeS000G007082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P02AtanDown ^ 2) 3 q11EdgeS000G007082P02AtanP3 q11EdgeS000G007082P02AtanP4 q11EdgeS000G007082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e6da2c888e6e2e3b : q11EdgeS000G007082P02AtanP5 = N3.frac (625923608726767752125238006815365085631829093785284712300768565846462641293205425245752287032249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G007082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P02AtanP5_exact : (q11EdgeS000G007082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G007082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G007082P02AtanP5 = N3.frac (625923608726767752125238006815365085631829093785284712300768565846462641293205425245752287032249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e6da2c888e6e2e3b
  have hBridge2 : q11EdgeS000G007082P02AtanP4 = N3.frac (43372760703247408263556092782820673139677465832781750391599152334264753919201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_695e24f8e0063492
  have hBridge3 : q11EdgeS000G007082P02AtanDown = N3.frac (3798849893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3798849893 : Int) * (3798849893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14431260509546111449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P02AtanDown ^ 2) = (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) := pow_two q11EdgeS000G007082P02AtanDown
  have hBridge10 : (q11EdgeS000G007082P02AtanDown ^ 2) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43372760703247408263556092782820673139677465832781750391599152334264753919201 : Int) * (14431260509546111449 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (625923608726767752125238006815365085631829093785284712300768565846462641293205425245752287032249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P02AtanP4 * (q11EdgeS000G007082P02AtanDown ^ 2)) = N3.frac (625923608726767752125238006815365085631829093785284712300768565846462641293205425245752287032249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (625923608726767752125238006815365085631829093785284712300768565846462641293205425245752287032249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (625923608726767752125238006815365085631829093785284712300768565846462641293205425245752287032249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P02AtanP4 * (q11EdgeS000G007082P02AtanDown ^ 2)) = q11EdgeS000G007082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P02AtanDown ^ 2) 4 q11EdgeS000G007082P02AtanP4 q11EdgeS000G007082P02AtanP5 q11EdgeS000G007082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ff2405c1321fa239 : q11EdgeS000G007082P02AtanP6 = N3.frac (9032866656611195281384732252180037572067829416959243860874946663760743317946531767934576248480546765720986411118801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G007082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P02AtanP6_exact : (q11EdgeS000G007082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G007082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G007082P02AtanP6 = N3.frac (9032866656611195281384732252180037572067829416959243860874946663760743317946531767934576248480546765720986411118801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ff2405c1321fa239
  have hBridge2 : q11EdgeS000G007082P02AtanP5 = N3.frac (625923608726767752125238006815365085631829093785284712300768565846462641293205425245752287032249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e6da2c888e6e2e3b
  have hBridge3 : q11EdgeS000G007082P02AtanDown = N3.frac (3798849893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3798849893 : Int) * (3798849893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14431260509546111449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P02AtanDown ^ 2) = (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanDown) := pow_two q11EdgeS000G007082P02AtanDown
  have hBridge10 : (q11EdgeS000G007082P02AtanDown ^ 2) = N3.frac (14431260509546111449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (625923608726767752125238006815365085631829093785284712300768565846462641293205425245752287032249 : Int) * (14431260509546111449 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (9032866656611195281384732252180037572067829416959243860874946663760743317946531767934576248480546765720986411118801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P02AtanP5 * (q11EdgeS000G007082P02AtanDown ^ 2)) = N3.frac (9032866656611195281384732252180037572067829416959243860874946663760743317946531767934576248480546765720986411118801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9032866656611195281384732252180037572067829416959243860874946663760743317946531767934576248480546765720986411118801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (9032866656611195281384732252180037572067829416959243860874946663760743317946531767934576248480546765720986411118801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P02AtanP5 * (q11EdgeS000G007082P02AtanDown ^ 2)) = q11EdgeS000G007082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P02AtanDown ^ 2) 5 q11EdgeS000G007082P02AtanP5 q11EdgeS000G007082P02AtanP6 q11EdgeS000G007082P02AtanP5_exact hBridge19
def q11EdgeS000G007082P02AtanSeries : QI := ⟨((130415671849521605688489014408828039371326684407609087146647289545011462288408175212861075351311326596748912379624964095879349555395781110316123354377096547 : Rat) / (45045 * 2 ^ 507)), ((130415671866687030914195053472626584978921008317315128115798346815397713320728771736130523171755209546711370427940949366283697814656694889101264169961648797 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G007082P02AtanShifted : QI := ⟨((130415671849521605688489014408828039371326684407609087146647289545011462288408175212861075351311326596748912379624964095879349555395781110316123354377096547 : Rat) / (45045 * 2 ^ 507)), ((130415671866687030914195053472626584978921008317315128115798346815397713320728771736130523171755209546711370427940949366283697814656694889101264169961648797 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G007082P02AtanPositive : QI := ⟨((562975725947623234547638030818845433042349872465430276221858273149977726822580134269769384191209804541706752144800396184517091712451942200317221907857236475117887444632471 : Rat) / (859165191650390625 * 2 ^ 507)), ((562975725947950639052796912239376035313426657878058631847174400688417526269360844618200766748320304205208134493546905947015486302803762527196640533900452666776971716181097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G007082P02AtanValue : QI := ⟨((1719511247315 : Rat) / 1099511627776), ((1719511247317 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_57b1c640cbfa2d87 : q11EdgeS000G007082P02AtanSeries.lo = N3.frac (130415671849521605688489014408828039371326684407609087146647289545011462288408175212861075351311326596748912379624964095879349555395781110316123354377096547) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G007082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d887642db776f8c : q11EdgeS000G007082P02AtanSeries.hi = N3.frac (130415671866687030914195053472626584978921008317315128115798346815397713320728771736130523171755209546711370427940949366283697814656694889101264169961648797) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G007082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P02AtanSeries_exact : atser q11EdgeS000G007082P02AtanRatio = q11EdgeS000G007082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G007082P02AtanRatio q11EdgeS000G007082P02AtanDown q11EdgeS000G007082P02AtanUp q11EdgeS000G007082P02AtanH0 q11EdgeS000G007082P02AtanP6 q11EdgeS000G007082P02AtanSeries
    q11EdgeS000G007082P02AtanDown_exact q11EdgeS000G007082P02AtanUp_exact q11EdgeS000G007082P02AtanH0_exact q11EdgeS000G007082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P02AtanDown = N3.frac (3798849893) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G007082P02AtanUp = N3.frac (7597699787) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G007082P02AtanH0 = N3.frac (8737649824432264899331332439534715099826887114157655061492574119287975330718709105658405095599079626486367082568917130077) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f0ed480277f90186
  have hBridge7 : q11EdgeS000G007082P02AtanP6 = N3.frac (9032866656611195281384732252180037572067829416959243860874946663760743317946531767934576248480546765720986411118801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ff2405c1321fa239
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (3798849893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3798849893 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G007082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3798849893 : Int) * (8737649824432264899331332439534715099826887114157655061492574119287975330718709105658405095599079626486367082568917130077 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (33193020100615978298572488009473881426762854432140886715481973613351694321287407699128557891967218409976215557575653004718878531761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanH0) = N3.frac (33193020100615978298572488009473881426762854432140886715481973613351694321287407699128557891967218409976215557575653004718878531761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3798849893 : Int) * (9032866656611195281384732252180037572067829416959243860874946663760743317946531767934576248480546765720986411118801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (34314504531950706937290495008027784747385853569357875926245698020008206730981647186339365812540666493540665295733111189138293 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanP6) = N3.frac (34314504531950706937290495008027784747385853569357875926245698020008206730981647186339365812540666493540665295733111189138293) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34314504531950706937290495008027784747385853569357875926245698020008206730981647186339365812540666493540665295733111189138293 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (34314504531950706937290495008027784747385853569357875926245698020008206730981647186339365812540666493540665295733111189138293 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanP6) / (13 : Rat)) = N3.frac (34314504531950706937290495008027784747385853569357875926245698020008206730981647186339365812540666493540665295733111189138293) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((33193020100615978298572488009473881426762854432140886715481973613351694321287407699128557891967218409976215557575653004718878531761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (34314504531950706937290495008027784747385853569357875926245698020008206730981647186339365812540666493540665295733111189138293 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (130415671849521605688489014408828039371326684407609087146647289545011462288408175212861075351311326596748912379624964095879349555395781110316123354377096547 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanH0) - ((q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanP6) / (13 : Rat))) = N3.frac (130415671849521605688489014408828039371326684407609087146647289545011462288408175212861075351311326596748912379624964095879349555395781110316123354377096547) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((33193020100615978298572488009473881426762854432140886715481973613351694321287407699128557891967218409976215557575653004718878531761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (34314504531950706937290495008027784747385853569357875926245698020008206730981647186339365812540666493540665295733111189138293 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (130415671849521605688489014646627555777745083483032217552279837844395427524058255381743762629968199242451727380956769176786168355632591609746583895105467037 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanH0) + ((q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanP6) / (13 : Rat))) = N3.frac (130415671849521605688489014646627555777745083483032217552279837844395427524058255381743762629968199242451727380956769176786168355632591609746583895105467037) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7597699787 : Int) * 549755813888 - (3798849893 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G007082P02AtanUp - q11EdgeS000G007082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((130415671849521605688489014646627555777745083483032217552279837844395427524058255381743762629968199242451727380956769176786168355632591609746583895105467037 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (130415671866687030914195053472626584978921008317315128115798346815397713320728771736130523171755209546711370427940949366283697814656694889101264169961648797 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanH0) + ((q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G007082P02AtanUp - q11EdgeS000G007082P02AtanDown)) = N3.frac (130415671866687030914195053472626584978921008317315128115798346815397713320728771736130523171755209546711370427940949366283697814656694889101264169961648797) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G007082P02AtanSeries.lo = N3.frac (130415671849521605688489014408828039371326684407609087146647289545011462288408175212861075351311326596748912379624964095879349555395781110316123354377096547) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_57b1c640cbfa2d87
  have hBridge52 : q11EdgeS000G007082P02AtanSeries.hi = N3.frac (130415671866687030914195053472626584978921008317315128115798346815397713320728771736130523171755209546711370427940949366283697814656694889101264169961648797) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0d887642db776f8c
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (130415671849521605688489014408828039371326684407609087146647289545011462288408175212861075351311326596748912379624964095879349555395781110316123354377096547 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (130415671849521605688489014408828039371326684407609087146647289545011462288408175212861075351311326596748912379624964095879349555395781110316123354377096547 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanH0) - ((q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanP6) / (13 : Rat))) = q11EdgeS000G007082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (130415671866687030914195053472626584978921008317315128115798346815397713320728771736130523171755209546711370427940949366283697814656694889101264169961648797 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (130415671866687030914195053472626584978921008317315128115798346815397713320728771736130523171755209546711370427940949366283697814656694889101264169961648797 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanH0) + ((q11EdgeS000G007082P02AtanDown * q11EdgeS000G007082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G007082P02AtanUp - q11EdgeS000G007082P02AtanDown)) = q11EdgeS000G007082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_76e59a2652d59268 : q11EdgeS000G007082P02AtanShifted.lo = N3.frac (130415671849521605688489014408828039371326684407609087146647289545011462288408175212861075351311326596748912379624964095879349555395781110316123354377096547) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G007082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c33c7656642472e5 : q11EdgeS000G007082P02AtanShifted.hi = N3.frac (130415671866687030914195053472626584978921008317315128115798346815397713320728771736130523171755209546711370427940949366283697814656694889101264169961648797) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G007082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P02AtanShifted_exact : atanS q11EdgeS000G007082P02AtanReduced = q11EdgeS000G007082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G007082P02AtanReduced q11EdgeS000G007082P02AtanRatio q11EdgeS000G007082P02AtanIndex q11EdgeS000G007082P02AtanSeries q11EdgeS000G007082P02AtanShifted
    q11EdgeS000G007082P02AtanIndex_exact q11EdgeS000G007082P02AtanRatio_exact q11EdgeS000G007082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P02AtanSeries.lo = N3.frac (130415671849521605688489014408828039371326684407609087146647289545011462288408175212861075351311326596748912379624964095879349555395781110316123354377096547) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_57b1c640cbfa2d87
  have hBridge5 : q11EdgeS000G007082P02AtanSeries.hi = N3.frac (130415671866687030914195053472626584978921008317315128115798346815397713320728771736130523171755209546711370427940949366283697814656694889101264169961648797) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0d887642db776f8c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (130415671849521605688489014408828039371326684407609087146647289545011462288408175212861075351311326596748912379624964095879349555395781110316123354377096547 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (130415671849521605688489014408828039371326684407609087146647289545011462288408175212861075351311326596748912379624964095879349555395781110316123354377096547 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G007082P02AtanSeries.lo) = N3.frac (130415671849521605688489014408828039371326684407609087146647289545011462288408175212861075351311326596748912379624964095879349555395781110316123354377096547) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (130415671866687030914195053472626584978921008317315128115798346815397713320728771736130523171755209546711370427940949366283697814656694889101264169961648797 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (130415671866687030914195053472626584978921008317315128115798346815397713320728771736130523171755209546711370427940949366283697814656694889101264169961648797 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G007082P02AtanSeries.hi) = N3.frac (130415671866687030914195053472626584978921008317315128115798346815397713320728771736130523171755209546711370427940949366283697814656694889101264169961648797) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G007082P02AtanShifted.lo = N3.frac (130415671849521605688489014408828039371326684407609087146647289545011462288408175212861075351311326596748912379624964095879349555395781110316123354377096547) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76e59a2652d59268
  have hBridge17 : q11EdgeS000G007082P02AtanShifted.hi = N3.frac (130415671866687030914195053472626584978921008317315128115798346815397713320728771736130523171755209546711370427940949366283697814656694889101264169961648797) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c33c7656642472e5
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (130415671849521605688489014408828039371326684407609087146647289545011462288408175212861075351311326596748912379624964095879349555395781110316123354377096547 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (130415671849521605688489014408828039371326684407609087146647289545011462288408175212861075351311326596748912379624964095879349555395781110316123354377096547 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G007082P02AtanSeries.lo) = q11EdgeS000G007082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (130415671866687030914195053472626584978921008317315128115798346815397713320728771736130523171755209546711370427940949366283697814656694889101264169961648797 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (130415671866687030914195053472626584978921008317315128115798346815397713320728771736130523171755209546711370427940949366283697814656694889101264169961648797 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G007082P02AtanSeries.hi) = q11EdgeS000G007082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G007082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_27da6502eb534dff : q11EdgeS000G007082P02AtanPositive.lo = N3.frac (562975725947623234547638030818845433042349872465430276221858273149977726822580134269769384191209804541706752144800396184517091712451942200317221907857236475117887444632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G007082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_25755dc1ffd023c1 : q11EdgeS000G007082P02AtanPositive.hi = N3.frac (562975725947950639052796912239376035313426657878058631847174400688417526269360844618200766748320304205208134493546905947015486302803762527196640533900452666776971716181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G007082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P02AtanPositive_exact : atanP q11EdgeS000G007082P02AtanMagnitude = q11EdgeS000G007082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G007082P02AtanMagnitude q11EdgeS000G007082P02AtanReduced q11EdgeS000G007082P02AtanShifted q11EdgeS000G007082P02AtanPositive
    q11EdgeS000G007082P02AtanReduced_exact q11EdgeS000G007082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P02AtanMagnitude = N3.frac (9531892420662555781669) (65866021950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt7 : (1 : Int) * 65866021950000000000 < (9531892420662555781669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9466026398712555781668 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G007082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G007082P02AtanShifted.lo = N3.frac (130415671849521605688489014408828039371326684407609087146647289545011462288408175212861075351311326596748912379624964095879349555395781110316123354377096547) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76e59a2652d59268
  have hBridge24 : q11EdgeS000G007082P02AtanShifted.hi = N3.frac (130415671866687030914195053472626584978921008317315128115798346815397713320728771736130523171755209546711370427940949366283697814656694889101264169961648797) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c33c7656642472e5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (130415671866687030914195053472626584978921008317315128115798346815397713320728771736130523171755209546711370427940949366283697814656694889101264169961648797 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (562975725947623234547638030818845433042349872465430276221858273149977726822580134269769384191209804541706752144800396184517091712451942200317221907857236475117887444632471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082P02AtanShifted.hi) = N3.frac (562975725947623234547638030818845433042349872465430276221858273149977726822580134269769384191209804541706752144800396184517091712451942200317221907857236475117887444632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (130415671849521605688489014408828039371326684407609087146647289545011462288408175212861075351311326596748912379624964095879349555395781110316123354377096547 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (562975725947950639052796912239376035313426657878058631847174400688417526269360844618200766748320304205208134493546905947015486302803762527196640533900452666776971716181097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082P02AtanShifted.lo) = N3.frac (562975725947950639052796912239376035313426657878058631847174400688417526269360844618200766748320304205208134493546905947015486302803762527196640533900452666776971716181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G007082P02AtanPositive.lo = N3.frac (562975725947623234547638030818845433042349872465430276221858273149977726822580134269769384191209804541706752144800396184517091712451942200317221907857236475117887444632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27da6502eb534dff
  have hBridge46 : q11EdgeS000G007082P02AtanPositive.hi = N3.frac (562975725947950639052796912239376035313426657878058631847174400688417526269360844618200766748320304205208134493546905947015486302803762527196640533900452666776971716181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25755dc1ffd023c1
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (562975725947623234547638030818845433042349872465430276221858273149977726822580134269769384191209804541706752144800396184517091712451942200317221907857236475117887444632471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (562975725947623234547638030818845433042349872465430276221858273149977726822580134269769384191209804541706752144800396184517091712451942200317221907857236475117887444632471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082P02AtanShifted.hi) = q11EdgeS000G007082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (562975725947950639052796912239376035313426657878058631847174400688417526269360844618200766748320304205208134493546905947015486302803762527196640533900452666776971716181097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (562975725947950639052796912239376035313426657878058631847174400688417526269360844618200766748320304205208134493546905947015486302803762527196640533900452666776971716181097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082P02AtanShifted.lo) = q11EdgeS000G007082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G007082P02AtanValue_exact : atanI q11EdgeS000G007082P02AtanArgument = q11EdgeS000G007082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G007082P02AtanArgument q11EdgeS000G007082P02AtanMagnitude q11EdgeS000G007082P02AtanPositive q11EdgeS000G007082P02AtanValue
    q11EdgeS000G007082P02AtanMagnitude_exact q11EdgeS000G007082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P02AtanArgument = N3.frac (9531892420662555781669) (65866021950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt7 : (0 : Int) * 65866021950000000000 ≤ (9531892420662555781669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531892420662555781669 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G007082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082P02AtanPositive.lo = N3.frac (562975725947623234547638030818845433042349872465430276221858273149977726822580134269769384191209804541706752144800396184517091712451942200317221907857236475117887444632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27da6502eb534dff
  have hBridge10 : q11EdgeS000G007082P02AtanPositive.hi = N3.frac (562975725947950639052796912239376035313426657878058631847174400688417526269360844618200766748320304205208134493546905947015486302803762527196640533900452666776971716181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25755dc1ffd023c1
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1719511247315 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (562975725947623234547638030818845433042349872465430276221858273149977726822580134269769384191209804541706752144800396184517091712451942200317221907857236475117887444632471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 347976577419488002089122284841431766951525774281259936677084652770513963659618104992734946678279034816714627482998495064929746938996899692434010808740945742201263275114496 rfl
  have hInt13 : (562975725947623234547638030818845433042349872465430276221858273149977726822580134269769384191209804541706752144800396184517091712451942200317221907857236475117887444632471 : Int) * 1099511627776 < ((1719511247315 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12008481009910705271092876031613164229134970259779744578469203860077703476730931444562175657708154535975047044652733935583415466055364785317902094734254257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G007082P02AtanPositive.lo) = N3.frac (1719511247315) 1099511627776 := root129_rdn_cert (1719511247315 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1719511247317 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (562975725947950639052796912239376035313426657878058631847174400688417526269360844618200766748320304205208134493546905947015486302803762527196640533900452666776971716181097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 347976579398526794919872812661665569095320149865761999796294697252765414644626632166176592459397007360454015118632262688899256665818615207992158918625087210190240871350271 rfl
  have hInt17 : (562975725947950639052796912239376035313426657878058631847174400688417526269360844618200766748320304205208134493546905947015486302803762527196640533900452666776971716181097 : Int) * 1099511627776 ≤ (1719511247317 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12008479030871912440342348211379362085340594675277681459259159377826252491722404271120529876590181992235659409018966311613905739233649269759753984850112789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G007082P02AtanPositive.hi) = N3.frac (1719511247317) 1099511627776 := root129_rup_cert (1719511247317 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G007082P02AtanValue.lo = N3.frac (1719511247315) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G007082P02AtanValue.hi = N3.frac (1719511247317) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719511247315 : Int) * 1099511627776 = (1719511247315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G007082P02AtanPositive.lo) = q11EdgeS000G007082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719511247317 : Int) * 1099511627776 = (1719511247317 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G007082P02AtanPositive.hi) = q11EdgeS000G007082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G007082P02 : EV := ⟨⟨((-721023818051 : Rat) / 1099511627776), ((-11265997157 : Rat) / 17179869184)⟩, ⟨((1418801324953 : Rat) / 2199023255552), ((1418801324955 : Rat) / 2199023255552)⟩, ⟨((1719511247315 : Rat) / 1099511627776), ((1719511247317 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G007082P02AtU_exact : edge q11EdgeS000G007082P02U q11EdgeS000G007082Y = q11EdgeS000G007082P02 := by
  refine q11Edge082_exact q11EdgeS000G007082P02U q11EdgeS000G007082Y q11EdgeS000G007082P02LogArgument q11EdgeS000G007082P02AtanArgument q11EdgeS000G007082P02LogValue q11EdgeS000G007082P02AtanValue q11EdgeS000G007082P02
    q11EdgeS000G007082P02LogArgument_exact q11EdgeS000G007082P02AtanArgument_exact q11EdgeS000G007082P02LogValue_exact q11EdgeS000G007082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P02U = N3.frac (9531892420662555781669) (5000165455763525405000) := rfl
  have hBridge5 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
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
  have hInt17 : 0 < (5000165455763525405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000165455763525404999 rfl
  have hInt18 : (0 : Int) * 5000165455763525405000 ≤ (9531892420662555781669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531892420662555781669 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G007082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000033091152705081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000033091152705080 rfl
  have hInt22 : (0 : Int) * 1000033091152705081 ≤ (13173204390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13173204390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G007082P02LogValue.lo = N3.frac (1418801324953) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G007082P02LogValue.hi = N3.frac (1418801324955) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1418801324953 : Int) * (2199023255552 : Int) = (1418801324953 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P02LogValue.lo) = N3.frac (1418801324953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1418801324955 : Int) * (2199023255552 : Int) = (1418801324955 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P02LogValue.hi) = N3.frac (1418801324955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G007082P02AtanValue.lo = N3.frac (1719511247315) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G007082P02AtanValue.hi = N3.frac (1719511247317) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1418801324953 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780221930599 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P02LogValue.lo) - (1 : Rat)) = N3.frac (-780221930599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9531892420662555781669 : Int) * (-780221930599 : Int) * (10995480118831757477959759298560000 : Int) = (-7436991506711314710683316714389731 : Int) * 5000165455763525405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7436991506711314710683316714389731) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13173204390000000 : Int) * (1719511247315 : Int) * (8590218842837310529656061952 : Int) = (176964633685815107131640625 : Int) * 1000033091152705081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G007082Y * q11EdgeS000G007082P02AtanValue.lo) = N3.frac (176964633685815107131640625) (8590218842837310529656061952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7436991506711314710683316714389731 : Int) * 8590218842837310529656061952 + (176964633685815107131640625 : Int) * 10995480118831757477959759298560000) * (10995480118831757477959759298560000 : Int) = (-7210476775593471373554816714389731 : Int) * 10995480118831757477959759298560000 * 8590218842837310529656061952 := rfl
  have hBridge57 : ((q11EdgeS000G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P02AtanValue.lo)) = N3.frac (-7210476775593471373554816714389731) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1418801324955 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780221930597 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P02LogValue.hi) - (1 : Rat)) = N3.frac (-780221930597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9531892420662555781669 : Int) * (-780221930597 : Int) * (10995480118831757477959759298560000 : Int) = (-7436991506692250925841991602826393 : Int) * 5000165455763525405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7436991506692250925841991602826393) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13173204390000000 : Int) * (1719511247317 : Int) * (8590218842837310529656061952 : Int) = (176964633686020938450234375 : Int) * 1000033091152705081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G007082Y * q11EdgeS000G007082P02AtanValue.hi) = N3.frac (176964633686020938450234375) (8590218842837310529656061952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7436991506692250925841991602826393 : Int) * 8590218842837310529656061952 + (176964633686020938450234375 : Int) * 10995480118831757477959759298560000) * (10995480118831757477959759298560000 : Int) = (-7210476775574144124625691602826393 : Int) * 10995480118831757477959759298560000 * 8590218842837310529656061952 := rfl
  have hBridge77 : ((q11EdgeS000G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P02AtanValue.hi)) = N3.frac (-7210476775574144124625691602826393) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995480118831757477959759298560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-721023818051 : Int) * 10995480118831757477959759298560000 ≤ (-7210476775593471373554816714389731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10115384093301045980695612037791744 rfl
  have hInt80 : (-7210476775593471373554816714389731 : Int) * 1099511627776 < ((-721023818051 : Int)+1) * 10995480118831757477959759298560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 880096025530711497264147260768255 rfl
  have hBridge81 : (rdn ((q11EdgeS000G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P02AtanValue.lo))) = N3.frac (-721023818051) 1099511627776 := root129_rdn_cert (-721023818051 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995480118831757477959759298560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-721023818048 : Int)-1) * 10995480118831757477959759298560000 < (-7210476775574144124625691602826393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9374958786131835295339457944748031 rfl
  have hInt84 : (-7210476775574144124625691602826393 : Int) * 1099511627776 ≤ (-721023818048 : Int) * 10995480118831757477959759298560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1620521332699922182620301353811968 rfl
  have hBridge85 : (rup ((q11EdgeS000G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P02AtanValue.hi))) = N3.frac (-721023818048) 1099511627776 := root129_rup_cert (-721023818048 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G007082P02.g.lo = N3.frac (-721023818051) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-721023818051 : Int) * 1099511627776 = (-721023818051 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P02AtanValue.lo))) = q11EdgeS000G007082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G007082P02.g.hi = N3.frac (-11265997157) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-721023818048 : Int) * 17179869184 = (-11265997157 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P02AtanValue.hi))) = q11EdgeS000G007082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G007082P02.l.lo = N3.frac (1418801324953) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1418801324953 : Int) * 2199023255552 = (1418801324953 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P02LogValue.lo) = q11EdgeS000G007082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G007082P02.l.hi = N3.frac (1418801324955) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1418801324955 : Int) * 2199023255552 = (1418801324955 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P02LogValue.hi) = q11EdgeS000G007082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G007082P02.a.lo = N3.frac (1719511247315) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1719511247315 : Int) * 1099511627776 = (1719511247315 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G007082P02AtanValue.lo = q11EdgeS000G007082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G007082P02.a.hi = N3.frac (1719511247317) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1719511247317 : Int) * 1099511627776 = (1719511247317 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G007082P02AtanValue.hi = q11EdgeS000G007082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G007082P02_exact : edge (q11EdgeS000G007082X - pinnedEdge 2) q11EdgeS000G007082Y = q11EdgeS000G007082P02 := by
  rw [q11EdgeS000G007082P02U_exact]
  exact q11EdgeS000G007082P02AtU_exact

end Li2Lean.P0.Q11Data
end
