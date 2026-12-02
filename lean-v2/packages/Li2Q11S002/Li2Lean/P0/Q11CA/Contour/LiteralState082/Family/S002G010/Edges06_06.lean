/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G010.Coordinates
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
def q11EdgeS002G010082P06U : Rat := ((11206722853935481521 : Rat) / 8038669054133645000)
def q11EdgeS002G010082P06LogArgument : Rat := ((127212912219177805845774924502132473441 : Rat) / 64620200161885910767461520986025000000)
def q11EdgeS002G010082P06AtanArgument : Rat := ((3735574284645160507 : Rat) / 424561878000000000)
theorem q11EdgeS002G010082P06U_exact : q11EdgeS002G010082X - pinnedEdge 6 = q11EdgeS002G010082P06U := by
  have hBridge1 : q11EdgeS002G010082X = N3.frac (19245391908069126521) (8038669054133645000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19245391908069126521 : Int) * 32 - (32 : Int) * 8038669054133645000) * (8038669054133645000 : Int) = (11206722853935481521 : Int) * 8038669054133645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G010082X - pinnedEdge 6) = N3.frac (11206722853935481521) (8038669054133645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G010082P06U = N3.frac (11206722853935481521) (8038669054133645000) := rfl
  have hInt9 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11206722853935481521 : Int) * 8038669054133645000 = (11206722853935481521 : Int) * 8038669054133645000 := rfl
  have hBridge12 : (q11EdgeS002G010082X - pinnedEdge 6) = q11EdgeS002G010082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G010082P06LogArgument_exact : q11EdgeS002G010082P06U ^ 2 + q11EdgeS002G010082Y ^ 2 = q11EdgeS002G010082P06LogArgument := by
  have hBridge1 : q11EdgeS002G010082P06U = N3.frac (11206722853935481521) (8038669054133645000) := rfl
  have hInt2 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11206722853935481521 : Int) * (11206722853935481521 : Int) * (64620200161885910767461520986025000000 : Int) = (125590637124919823889774924502132473441 : Int) * 8038669054133645000 * 8038669054133645000 := rfl
  have hBridge6 : (q11EdgeS002G010082P06U * q11EdgeS002G010082P06U) = N3.frac (125590637124919823889774924502132473441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P06U ^ 2) = (q11EdgeS002G010082P06U * q11EdgeS002G010082P06U) := pow_two q11EdgeS002G010082P06U
  have hBridge8 : (q11EdgeS002G010082P06U ^ 2) = N3.frac (125590637124919823889774924502132473441) (64620200161885910767461520986025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt10 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2584808006475436430698460839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (254737126800000 : Int) * (254737126800000 : Int) * (2584808006475436430698460839441 : Int) = (64891003770319278240000000000 : Int) * 1607733810826729 * 1607733810826729 := rfl
  have hBridge14 : (q11EdgeS002G010082Y * q11EdgeS002G010082Y) = N3.frac (64891003770319278240000000000) (2584808006475436430698460839441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G010082Y ^ 2) = (q11EdgeS002G010082Y * q11EdgeS002G010082Y) := pow_two q11EdgeS002G010082Y
  have hBridge16 : (q11EdgeS002G010082Y ^ 2) = N3.frac (64891003770319278240000000000) (2584808006475436430698460839441) := hBridge15.trans hBridge14
  have hInt17 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2584808006475436430698460839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((125590637124919823889774924502132473441 : Int) * 2584808006475436430698460839441 + (64891003770319278240000000000 : Int) * 64620200161885910767461520986025000000) * (64620200161885910767461520986025000000 : Int) = (127212912219177805845774924502132473441 : Int) * 64620200161885910767461520986025000000 * 2584808006475436430698460839441 := rfl
  have hBridge21 : ((q11EdgeS002G010082P06U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = N3.frac (127212912219177805845774924502132473441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G010082P06LogArgument = N3.frac (127212912219177805845774924502132473441) (64620200161885910767461520986025000000) := rfl
  have hInt23 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127212912219177805845774924502132473441 : Int) * 64620200161885910767461520986025000000 = (127212912219177805845774924502132473441 : Int) * 64620200161885910767461520986025000000 := rfl
  have hBridge26 : ((q11EdgeS002G010082P06U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = q11EdgeS002G010082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G010082P06AtanArgument_exact : q11EdgeS002G010082P06U / q11EdgeS002G010082Y = q11EdgeS002G010082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G010082P06U = N3.frac (11206722853935481521) (8038669054133645000) := rfl
  have hBridge2 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (424561878000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (254737126800000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11206722853935481521 : Int) * 1607733810826729 * (424561878000000000 : Int) = (3735574284645160507 : Int) * 8038669054133645000 * (254737126800000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G010082P06U / q11EdgeS002G010082Y) = N3.frac (3735574284645160507) (424561878000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G010082P06AtanArgument = N3.frac (3735574284645160507) (424561878000000000) := rfl
  have hInt10 : (424561878000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (424561878000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3735574284645160507 : Int) * 424561878000000000 = (3735574284645160507 : Int) * 424561878000000000 := rfl
  have hBridge13 : (q11EdgeS002G010082P06U / q11EdgeS002G010082Y) = q11EdgeS002G010082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G010082P06LogK : Int := 1
def q11EdgeS002G010082P06LogDown : Rat := ((1082262789637 : Rat) / 1099511627776)
def q11EdgeS002G010082P06LogUp : Rat := ((541131394819 : Rat) / 549755813888)
def q11EdgeS002G010082P06LogY : Rat := ((-17248838139 : Rat) / 2181774417413)
theorem q11EdgeS002G010082P06LogK_exact : logRed q11EdgeS002G010082P06LogArgument = q11EdgeS002G010082P06LogK := by
  have hBridge1 : q11EdgeS002G010082P06LogArgument = N3.frac (127212912219177805845774924502132473441) (64620200161885910767461520986025000000) := rfl
  have hInt2 : (64620200161885910767461520986025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-22873352490708204707950201102308063839 : Int) * 127212912219177805845774924502132473441 + (45029043167139798551244091928615012992 : Int) * 64620200161885910767461520986025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G010082P06LogArgument.num = (127212912219177805845774924502132473441 : Int) ∧ q11EdgeS002G010082P06LogArgument.den = (64620200161885910767461520986025000000 : Nat) := N3.canonical hInt2 (-22873352490708204707950201102308063839) (45029043167139798551244091928615012992) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 127212912219177805845774924502132473441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (127212912219177805845774924502132473441 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 127212912219177805845774924502132473441 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64620200161885910767461520986025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64620200161885910767461520986025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64620200161885910767461520986025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (129240400323771821534923041972050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127212912219177805845774924502132473441 : Int) * 1 * (129240400323771821534923041972050000000 : Int) = (127212912219177805845774924502132473441 : Int) * 64620200161885910767461520986025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G010082P06LogArgument / pow2z (1 : Int)) = N3.frac (127212912219177805845774924502132473441) (129240400323771821534923041972050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (129240400323771821534923041972050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129240400323771821534923041972049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (127212912219177805845774924502132473441 : Int) * 3 ≤ (4 : Int) * 129240400323771821534923041972050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135322864637553868602367394381802579677 rfl
  have hBridge42 : (q11EdgeS002G010082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (129240400323771821534923041972050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129240400323771821534923041972049999999 rfl
  have hInt45 : (2 : Int) * 129240400323771821534923041972050000000 ≤ (127212912219177805845774924502132473441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123157936009989774467478689562297420323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G010082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (126 : Int) - 125 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G010082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G010082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 127212912219177805845774924502132473441 : Int) - (Nat.log2 64620200161885910767461520986025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G010082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G010082P06LogDown_exact : rdn (q11EdgeS002G010082P06LogArgument / pow2z q11EdgeS002G010082P06LogK) = q11EdgeS002G010082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G010082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G010082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P06LogArgument = N3.frac (127212912219177805845774924502132473441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (129240400323771821534923041972050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127212912219177805845774924502132473441 : Int) * 1 * (129240400323771821534923041972050000000 : Int) = (127212912219177805845774924502132473441 : Int) * 64620200161885910767461520986025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P06LogArgument / pow2z q11EdgeS002G010082P06LogK) = N3.frac (127212912219177805845774924502132473441) (129240400323771821534923041972050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (129240400323771821534923041972050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1082262789637 : Int) * 129240400323771821534923041972050000000 ≤ (127212912219177805845774924502132473441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25660209621353028682311472657147897216 rfl
  have hInt18 : (127212912219177805845774924502132473441 : Int) * 1099511627776 < ((1082262789637 : Int)+1) * 129240400323771821534923041972050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103580190702418792852611569314902102783 rfl
  have hBridge19 : (rdn (q11EdgeS002G010082P06LogArgument / pow2z q11EdgeS002G010082P06LogK)) = N3.frac (1082262789637) 1099511627776 := root129_rdn_cert (1082262789637 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082P06LogDown = N3.frac (1082262789637) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1082262789637 : Int) * 1099511627776 = (1082262789637 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G010082P06LogArgument / pow2z q11EdgeS002G010082P06LogK)) = q11EdgeS002G010082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082P06LogUp_exact : rup (q11EdgeS002G010082P06LogArgument / pow2z q11EdgeS002G010082P06LogK) = q11EdgeS002G010082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G010082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G010082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P06LogArgument = N3.frac (127212912219177805845774924502132473441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (129240400323771821534923041972050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127212912219177805845774924502132473441 : Int) * 1 * (129240400323771821534923041972050000000 : Int) = (127212912219177805845774924502132473441 : Int) * 64620200161885910767461520986025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P06LogArgument / pow2z q11EdgeS002G010082P06LogK) = N3.frac (127212912219177805845774924502132473441) (129240400323771821534923041972050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (129240400323771821534923041972050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1082262789638 : Int)-1) * 129240400323771821534923041972050000000 < (127212912219177805845774924502132473441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25660209621353028682311472657147897215 rfl
  have hInt18 : (127212912219177805845774924502132473441 : Int) * 1099511627776 ≤ (1082262789638 : Int) * 129240400323771821534923041972050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103580190702418792852611569314902102784 rfl
  have hBridge19 : (rup (q11EdgeS002G010082P06LogArgument / pow2z q11EdgeS002G010082P06LogK)) = N3.frac (1082262789638) 1099511627776 := root129_rup_cert (1082262789638 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082P06LogUp = N3.frac (541131394819) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1082262789638 : Int) * 549755813888 = (541131394819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G010082P06LogArgument / pow2z q11EdgeS002G010082P06LogK)) = q11EdgeS002G010082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082P06LogY_exact : logCoordinate q11EdgeS002G010082P06LogDown = q11EdgeS002G010082P06LogY := by
  have hBridge1 : q11EdgeS002G010082P06LogDown = N3.frac (1082262789637) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1082262789637 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-17248838139 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G010082P06LogDown - (1 : Rat)) = N3.frac (-17248838139) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1082262789637 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2181774417413 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G010082P06LogDown + (1 : Rat)) = N3.frac (2181774417413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-17248838139 : Int) * 1099511627776 * (2181774417413 : Int) = (-17248838139 : Int) * 1099511627776 * (2181774417413 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G010082P06LogDown - (1 : Rat)) / (q11EdgeS002G010082P06LogDown + (1 : Rat))) = N3.frac (-17248838139) (2181774417413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G010082P06LogDown = ((q11EdgeS002G010082P06LogDown - (1 : Rat)) / (q11EdgeS002G010082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G010082P06LogDown = N3.frac (-17248838139) (2181774417413) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G010082P06LogY = N3.frac (-17248838139) (2181774417413) := rfl
  have hInt23 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-17248838139 : Int) * 2181774417413 = (-17248838139 : Int) * 2181774417413 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G010082P06LogDown = q11EdgeS002G010082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G010082P06LogH0 : Rat := ((940953644850356359985792466040200826809640175569238857906803789030124458228089004609882992694101390172569270780319924785151148 : Rat) / 940934040420504488547301983068711262252705104792374578871584891932540310598451241922812216787444358036600348062467532793631865)
def q11EdgeS002G010082P06LogH1 : Rat := ((197676834303439918099550453322020902764690634554369280017765691300177242560646956620993394125813104769 : Rat) / 593008263084151340206286965896310043095775312033164046909063458681149504348121647178614629919895774755)
def q11EdgeS002G010082P06LogH2 : Rat := ((8305565073715609358936536452988550651385266961014533459533414263372104623968 : Rat) / 41525971355125822405826563255430902877570064726426969437699592574616640163465)
def q11EdgeS002G010082P06LogH3 : Rat := ((249260337424349005855203480664997076667192643683655 : Rat) / 1744737540099363162586543929941231043596547222041597)
def q11EdgeS002G010082P06LogH4 : Rat := ((52364213395010499922588148 : Rat) / 471253821239305720203644331)
def q11EdgeS002G010082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082P06LogP1 : Rat := ((297522417145420983321 : Rat) / 4760139608477835557612569)
def q11EdgeS002G010082P06LogP2 : Rat := ((88519588704053893901508476104046560189041 : Rat) / 22658929092199521592033038051184818748007106779761)
def q11EdgeS002G010082P06LogP3 : Rat := ((26336561995948617844352363066599043788246137121954953867985161 : Rat) / 107859665857469668586562501962158189292389778510199920617401539154848416009)
def q11EdgeS002G010082P06LogP4 : Rat := ((7835717584334865731606371284352647441322662866362551802180934310203731533656499681 : Rat) / 513427067605325835676438931511956747269069534227847659661526804052943293807897530024774571359217121)
def q11EdgeS002G010082P06LogP5 : Rat := ((2331301635760188345977627797554698528170364024723110693341192144853994108060932116318672567253942820601 : Rat) / 2443984520572738931291693462516133148708324947512661243822298420604000806749224004994317446201154176718442462499915669593849)
def q11EdgeS002G010082P06LogP6 : Rat := ((693614497766445045360598416871091785194937071655713404727175204377980687793116599688617685379879036088502782303105716195921 : Rat) / 11633707518885008138069542472349781929705328099228791316807886180279971683767449432570277272521318990167799513592031474612860295315707642496327488081)
theorem q11EdgeS002G010082P06LogH6_exact : hsum (q11EdgeS002G010082P06LogY ^ 2) 6 0 = q11EdgeS002G010082P06LogH6 := by
  have hBridge1 : q11EdgeS002G010082P06LogY = N3.frac (-17248838139) (2181774417413) := rfl
  have hInt2 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17248838139 : Int) * (-17248838139 : Int) * (4760139608477835557612569 : Int) = (297522417145420983321 : Int) * 2181774417413 * 2181774417413 := rfl
  have hBridge6 : (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) = N3.frac (297522417145420983321) (4760139608477835557612569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P06LogY ^ 2) = (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) := pow_two q11EdgeS002G010082P06LogY
  have hBridge8 : (q11EdgeS002G010082P06LogY ^ 2) = N3.frac (297522417145420983321) (4760139608477835557612569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G010082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G010082P06LogH5_exact : hsum (q11EdgeS002G010082P06LogY ^ 2) 5 1 = q11EdgeS002G010082P06LogH5 := by
  have hBridge1 : q11EdgeS002G010082P06LogY = N3.frac (-17248838139) (2181774417413) := rfl
  have hInt2 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17248838139 : Int) * (-17248838139 : Int) * (4760139608477835557612569 : Int) = (297522417145420983321 : Int) * 2181774417413 * 2181774417413 := rfl
  have hBridge6 : (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) = N3.frac (297522417145420983321) (4760139608477835557612569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P06LogY ^ 2) = (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) := pow_two q11EdgeS002G010082P06LogY
  have hBridge8 : (q11EdgeS002G010082P06LogY ^ 2) = N3.frac (297522417145420983321) (4760139608477835557612569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (297522417145420983321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4760139608477835557612569 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G010082P06LogY ^ 2) * q11EdgeS002G010082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082P06LogY ^ 2) * q11EdgeS002G010082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082P06LogY ^ 2) * q11EdgeS002G010082P06LogH6)) = q11EdgeS002G010082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P06LogY ^ 2) 5 0 q11EdgeS002G010082P06LogH6 q11EdgeS002G010082P06LogH5 q11EdgeS002G010082P06LogH6_exact hBridge32
theorem q11EdgeS002G010082P06LogH4_exact : hsum (q11EdgeS002G010082P06LogY ^ 2) 4 2 = q11EdgeS002G010082P06LogH4 := by
  have hBridge1 : q11EdgeS002G010082P06LogY = N3.frac (-17248838139) (2181774417413) := rfl
  have hInt2 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17248838139 : Int) * (-17248838139 : Int) * (4760139608477835557612569 : Int) = (297522417145420983321 : Int) * 2181774417413 * 2181774417413 := rfl
  have hBridge6 : (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) = N3.frac (297522417145420983321) (4760139608477835557612569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P06LogY ^ 2) = (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) := pow_two q11EdgeS002G010082P06LogY
  have hBridge8 : (q11EdgeS002G010082P06LogY ^ 2) = N3.frac (297522417145420983321) (4760139608477835557612569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P06LogH4 = N3.frac (52364213395010499922588148) (471253821239305720203644331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52361535693256191133738259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (297522417145420983321 : Int) * (1 : Int) * (52361535693256191133738259 : Int) = (297522417145420983321 : Int) * 4760139608477835557612569 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G010082P06LogY ^ 2) * q11EdgeS002G010082P06LogH5) = N3.frac (297522417145420983321) (52361535693256191133738259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52361535693256191133738259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (471253821239305720203644331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52361535693256191133738259 + (297522417145420983321 : Int) * 9) * (471253821239305720203644331 : Int) = (52364213395010499922588148 : Int) * 9 * 52361535693256191133738259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082P06LogY ^ 2) * q11EdgeS002G010082P06LogH5)) = N3.frac (52364213395010499922588148) (471253821239305720203644331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (471253821239305720203644331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (471253821239305720203644331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52364213395010499922588148 : Int) * 471253821239305720203644331 = (52364213395010499922588148 : Int) * 471253821239305720203644331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082P06LogY ^ 2) * q11EdgeS002G010082P06LogH5)) = q11EdgeS002G010082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P06LogY ^ 2) 4 1 q11EdgeS002G010082P06LogH5 q11EdgeS002G010082P06LogH4 q11EdgeS002G010082P06LogH5_exact hBridge32
theorem q11EdgeS002G010082P06LogH3_exact : hsum (q11EdgeS002G010082P06LogY ^ 2) 3 3 = q11EdgeS002G010082P06LogH3 := by
  have hBridge1 : q11EdgeS002G010082P06LogY = N3.frac (-17248838139) (2181774417413) := rfl
  have hInt2 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17248838139 : Int) * (-17248838139 : Int) * (4760139608477835557612569 : Int) = (297522417145420983321 : Int) * 2181774417413 * 2181774417413 := rfl
  have hBridge6 : (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) = N3.frac (297522417145420983321) (4760139608477835557612569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P06LogY ^ 2) = (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) := pow_two q11EdgeS002G010082P06LogY
  have hBridge8 : (q11EdgeS002G010082P06LogY ^ 2) = N3.frac (297522417145420983321) (4760139608477835557612569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P06LogH3 = N3.frac (249260337424349005855203480664997076667192643683655) (1744737540099363162586543929941231043596547222041597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P06LogH4 = N3.frac (52364213395010499922588148) (471253821239305720203644331) := rfl
  have hInt19 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (471253821239305720203644331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (249248220014194737512363418563033006228078174577371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (297522417145420983321 : Int) * (52364213395010499922588148 : Int) * (249248220014194737512363418563033006228078174577371 : Int) = (1731058593466906120008871709152919873495586612 : Int) * 4760139608477835557612569 * 471253821239305720203644331 := rfl
  have hBridge23 : ((q11EdgeS002G010082P06LogY ^ 2) * q11EdgeS002G010082P06LogH4) = N3.frac (1731058593466906120008871709152919873495586612) (249248220014194737512363418563033006228078174577371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249248220014194737512363418563033006228078174577371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1744737540099363162586543929941231043596547222041597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 249248220014194737512363418563033006228078174577371 + (1731058593466906120008871709152919873495586612 : Int) * 7) * (1744737540099363162586543929941231043596547222041597 : Int) = (249260337424349005855203480664997076667192643683655 : Int) * 7 * 249248220014194737512363418563033006228078174577371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082P06LogY ^ 2) * q11EdgeS002G010082P06LogH4)) = N3.frac (249260337424349005855203480664997076667192643683655) (1744737540099363162586543929941231043596547222041597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1744737540099363162586543929941231043596547222041597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1744737540099363162586543929941231043596547222041597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (249260337424349005855203480664997076667192643683655 : Int) * 1744737540099363162586543929941231043596547222041597 = (249260337424349005855203480664997076667192643683655 : Int) * 1744737540099363162586543929941231043596547222041597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082P06LogY ^ 2) * q11EdgeS002G010082P06LogH4)) = q11EdgeS002G010082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P06LogY ^ 2) 3 2 q11EdgeS002G010082P06LogH4 q11EdgeS002G010082P06LogH3 q11EdgeS002G010082P06LogH4_exact hBridge32
theorem q11EdgeS002G010082P06LogH2_exact : hsum (q11EdgeS002G010082P06LogY ^ 2) 2 4 = q11EdgeS002G010082P06LogH2 := by
  have hBridge1 : q11EdgeS002G010082P06LogY = N3.frac (-17248838139) (2181774417413) := rfl
  have hInt2 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17248838139 : Int) * (-17248838139 : Int) * (4760139608477835557612569 : Int) = (297522417145420983321 : Int) * 2181774417413 * 2181774417413 := rfl
  have hBridge6 : (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) = N3.frac (297522417145420983321) (4760139608477835557612569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P06LogY ^ 2) = (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) := pow_two q11EdgeS002G010082P06LogY
  have hBridge8 : (q11EdgeS002G010082P06LogY ^ 2) = N3.frac (297522417145420983321) (4760139608477835557612569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P06LogH2 = N3.frac (8305565073715609358936536452988550651385266961014533459533414263372104623968) (41525971355125822405826563255430902877570064726426969437699592574616640163465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P06LogH3 = N3.frac (249260337424349005855203480664997076667192643683655) (1744737540099363162586543929941231043596547222041597) := rfl
  have hInt19 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1744737540099363162586543929941231043596547222041597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8305194271025164481165312651086180575514012945285393887539918514923328032693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (297522417145420983321 : Int) * (249260337424349005855203480664997076667192643683655 : Int) * (8305194271025164481165312651086180575514012945285393887539918514923328032693 : Int) = (74160538088975554244760380474015174250803145827914398699149689755318255 : Int) * 4760139608477835557612569 * 1744737540099363162586543929941231043596547222041597 := rfl
  have hBridge23 : ((q11EdgeS002G010082P06LogY ^ 2) * q11EdgeS002G010082P06LogH3) = N3.frac (74160538088975554244760380474015174250803145827914398699149689755318255) (8305194271025164481165312651086180575514012945285393887539918514923328032693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8305194271025164481165312651086180575514012945285393887539918514923328032693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41525971355125822405826563255430902877570064726426969437699592574616640163465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8305194271025164481165312651086180575514012945285393887539918514923328032693 + (74160538088975554244760380474015174250803145827914398699149689755318255 : Int) * 5) * (41525971355125822405826563255430902877570064726426969437699592574616640163465 : Int) = (8305565073715609358936536452988550651385266961014533459533414263372104623968 : Int) * 5 * 8305194271025164481165312651086180575514012945285393887539918514923328032693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082P06LogY ^ 2) * q11EdgeS002G010082P06LogH3)) = N3.frac (8305565073715609358936536452988550651385266961014533459533414263372104623968) (41525971355125822405826563255430902877570064726426969437699592574616640163465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41525971355125822405826563255430902877570064726426969437699592574616640163465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41525971355125822405826563255430902877570064726426969437699592574616640163465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8305565073715609358936536452988550651385266961014533459533414263372104623968 : Int) * 41525971355125822405826563255430902877570064726426969437699592574616640163465 = (8305565073715609358936536452988550651385266961014533459533414263372104623968 : Int) * 41525971355125822405826563255430902877570064726426969437699592574616640163465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082P06LogY ^ 2) * q11EdgeS002G010082P06LogH3)) = q11EdgeS002G010082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P06LogY ^ 2) 2 3 q11EdgeS002G010082P06LogH3 q11EdgeS002G010082P06LogH2 q11EdgeS002G010082P06LogH3_exact hBridge32
theorem q11EdgeS002G010082P06LogH1_exact : hsum (q11EdgeS002G010082P06LogY ^ 2) 1 5 = q11EdgeS002G010082P06LogH1 := by
  have hBridge1 : q11EdgeS002G010082P06LogY = N3.frac (-17248838139) (2181774417413) := rfl
  have hInt2 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17248838139 : Int) * (-17248838139 : Int) * (4760139608477835557612569 : Int) = (297522417145420983321 : Int) * 2181774417413 * 2181774417413 := rfl
  have hBridge6 : (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) = N3.frac (297522417145420983321) (4760139608477835557612569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P06LogY ^ 2) = (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) := pow_two q11EdgeS002G010082P06LogY
  have hBridge8 : (q11EdgeS002G010082P06LogY ^ 2) = N3.frac (297522417145420983321) (4760139608477835557612569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P06LogH1 = N3.frac (197676834303439918099550453322020902764690634554369280017765691300177242560646956620993394125813104769) (593008263084151340206286965896310043095775312033164046909063458681149504348121647178614629919895774755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P06LogH2 = N3.frac (8305565073715609358936536452988550651385266961014533459533414263372104623968) (41525971355125822405826563255430902877570064726426969437699592574616640163465) := rfl
  have hInt19 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41525971355125822405826563255430902877570064726426969437699592574616640163465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197669421028050446735428988632103347698591770677721348969687819560383168116040549059538209973298591585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (297522417145420983321 : Int) * (8305565073715609358936536452988550651385266961014533459533414263372104623968 : Int) * (197669421028050446735428988632103347698591770677721348969687819560383168116040549059538209973298591585 : Int) = (2471091796490454707154896639185022032954625549310349359290579931358148202135853818394717504837728 : Int) * 4760139608477835557612569 * 41525971355125822405826563255430902877570064726426969437699592574616640163465 := rfl
  have hBridge23 : ((q11EdgeS002G010082P06LogY ^ 2) * q11EdgeS002G010082P06LogH2) = N3.frac (2471091796490454707154896639185022032954625549310349359290579931358148202135853818394717504837728) (197669421028050446735428988632103347698591770677721348969687819560383168116040549059538209973298591585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197669421028050446735428988632103347698591770677721348969687819560383168116040549059538209973298591585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (593008263084151340206286965896310043095775312033164046909063458681149504348121647178614629919895774755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197669421028050446735428988632103347698591770677721348969687819560383168116040549059538209973298591585 + (2471091796490454707154896639185022032954625549310349359290579931358148202135853818394717504837728 : Int) * 3) * (593008263084151340206286965896310043095775312033164046909063458681149504348121647178614629919895774755 : Int) = (197676834303439918099550453322020902764690634554369280017765691300177242560646956620993394125813104769 : Int) * 3 * 197669421028050446735428988632103347698591770677721348969687819560383168116040549059538209973298591585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082P06LogY ^ 2) * q11EdgeS002G010082P06LogH2)) = N3.frac (197676834303439918099550453322020902764690634554369280017765691300177242560646956620993394125813104769) (593008263084151340206286965896310043095775312033164046909063458681149504348121647178614629919895774755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (593008263084151340206286965896310043095775312033164046909063458681149504348121647178614629919895774755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (593008263084151340206286965896310043095775312033164046909063458681149504348121647178614629919895774755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197676834303439918099550453322020902764690634554369280017765691300177242560646956620993394125813104769 : Int) * 593008263084151340206286965896310043095775312033164046909063458681149504348121647178614629919895774755 = (197676834303439918099550453322020902764690634554369280017765691300177242560646956620993394125813104769 : Int) * 593008263084151340206286965896310043095775312033164046909063458681149504348121647178614629919895774755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082P06LogY ^ 2) * q11EdgeS002G010082P06LogH2)) = q11EdgeS002G010082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P06LogY ^ 2) 1 4 q11EdgeS002G010082P06LogH2 q11EdgeS002G010082P06LogH1 q11EdgeS002G010082P06LogH2_exact hBridge32
theorem q11EdgeS002G010082P06LogH0_exact : hsum (q11EdgeS002G010082P06LogY ^ 2) 0 6 = q11EdgeS002G010082P06LogH0 := by
  have hBridge1 : q11EdgeS002G010082P06LogY = N3.frac (-17248838139) (2181774417413) := rfl
  have hInt2 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17248838139 : Int) * (-17248838139 : Int) * (4760139608477835557612569 : Int) = (297522417145420983321 : Int) * 2181774417413 * 2181774417413 := rfl
  have hBridge6 : (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) = N3.frac (297522417145420983321) (4760139608477835557612569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P06LogY ^ 2) = (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) := pow_two q11EdgeS002G010082P06LogY
  have hBridge8 : (q11EdgeS002G010082P06LogY ^ 2) = N3.frac (297522417145420983321) (4760139608477835557612569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P06LogH0 = N3.frac (940953644850356359985792466040200826809640175569238857906803789030124458228089004609882992694101390172569270780319924785151148) (940934040420504488547301983068711262252705104792374578871584891932540310598451241922812216787444358036600348062467532793631865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P06LogH1 = N3.frac (197676834303439918099550453322020902764690634554369280017765691300177242560646956620993394125813104769) (593008263084151340206286965896310043095775312033164046909063458681149504348121647178614629919895774755) := rfl
  have hInt19 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (593008263084151340206286965896310043095775312033164046909063458681149504348121647178614629919895774755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (940934040420504488547301983068711262252705104792374578871584891932540310598451241922812216787444358036600348062467532793631865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (297522417145420983321 : Int) * (197676834303439918099550453322020902764690634554369280017765691300177242560646956620993394125813104769 : Int) * (940934040420504488547301983068711262252705104792374578871584891932540310598451241922812216787444358036600348062467532793631865 : Int) = (19604429851871438490482971489564556935070776864279035218897097584147629637762687070775906657032135968922717852391991519283 : Int) * 4760139608477835557612569 * 593008263084151340206286965896310043095775312033164046909063458681149504348121647178614629919895774755 := rfl
  have hBridge23 : ((q11EdgeS002G010082P06LogY ^ 2) * q11EdgeS002G010082P06LogH1) = N3.frac (19604429851871438490482971489564556935070776864279035218897097584147629637762687070775906657032135968922717852391991519283) (940934040420504488547301983068711262252705104792374578871584891932540310598451241922812216787444358036600348062467532793631865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (940934040420504488547301983068711262252705104792374578871584891932540310598451241922812216787444358036600348062467532793631865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (940934040420504488547301983068711262252705104792374578871584891932540310598451241922812216787444358036600348062467532793631865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 940934040420504488547301983068711262252705104792374578871584891932540310598451241922812216787444358036600348062467532793631865 + (19604429851871438490482971489564556935070776864279035218897097584147629637762687070775906657032135968922717852391991519283 : Int) * 1) * (940934040420504488547301983068711262252705104792374578871584891932540310598451241922812216787444358036600348062467532793631865 : Int) = (940953644850356359985792466040200826809640175569238857906803789030124458228089004609882992694101390172569270780319924785151148 : Int) * 1 * 940934040420504488547301983068711262252705104792374578871584891932540310598451241922812216787444358036600348062467532793631865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082P06LogY ^ 2) * q11EdgeS002G010082P06LogH1)) = N3.frac (940953644850356359985792466040200826809640175569238857906803789030124458228089004609882992694101390172569270780319924785151148) (940934040420504488547301983068711262252705104792374578871584891932540310598451241922812216787444358036600348062467532793631865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (940934040420504488547301983068711262252705104792374578871584891932540310598451241922812216787444358036600348062467532793631865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (940934040420504488547301983068711262252705104792374578871584891932540310598451241922812216787444358036600348062467532793631865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (940953644850356359985792466040200826809640175569238857906803789030124458228089004609882992694101390172569270780319924785151148 : Int) * 940934040420504488547301983068711262252705104792374578871584891932540310598451241922812216787444358036600348062467532793631865 = (940953644850356359985792466040200826809640175569238857906803789030124458228089004609882992694101390172569270780319924785151148 : Int) * 940934040420504488547301983068711262252705104792374578871584891932540310598451241922812216787444358036600348062467532793631865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082P06LogY ^ 2) * q11EdgeS002G010082P06LogH1)) = q11EdgeS002G010082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P06LogY ^ 2) 0 5 q11EdgeS002G010082P06LogH1 q11EdgeS002G010082P06LogH0 q11EdgeS002G010082P06LogH1_exact hBridge32
theorem q11EdgeS002G010082P06LogP0_exact : (q11EdgeS002G010082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G010082P06LogP0 := by
  have hBridge1 : q11EdgeS002G010082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G010082P06LogP1_exact : (q11EdgeS002G010082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G010082P06LogP1 := by
  have hBridge1 : q11EdgeS002G010082P06LogP1 = N3.frac (297522417145420983321) (4760139608477835557612569) := rfl
  have hBridge2 : q11EdgeS002G010082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082P06LogY = N3.frac (-17248838139) (2181774417413) := rfl
  have hInt4 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17248838139 : Int) * (-17248838139 : Int) * (4760139608477835557612569 : Int) = (297522417145420983321 : Int) * 2181774417413 * 2181774417413 := rfl
  have hBridge8 : (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) = N3.frac (297522417145420983321) (4760139608477835557612569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P06LogY ^ 2) = (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) := pow_two q11EdgeS002G010082P06LogY
  have hBridge10 : (q11EdgeS002G010082P06LogY ^ 2) = N3.frac (297522417145420983321) (4760139608477835557612569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (297522417145420983321 : Int) * (4760139608477835557612569 : Int) = (297522417145420983321 : Int) * 1 * 4760139608477835557612569 := rfl
  have hBridge15 : (q11EdgeS002G010082P06LogP0 * (q11EdgeS002G010082P06LogY ^ 2)) = N3.frac (297522417145420983321) (4760139608477835557612569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (297522417145420983321 : Int) * 4760139608477835557612569 = (297522417145420983321 : Int) * 4760139608477835557612569 := rfl
  have hBridge19 : (q11EdgeS002G010082P06LogP0 * (q11EdgeS002G010082P06LogY ^ 2)) = q11EdgeS002G010082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P06LogY ^ 2) 0 q11EdgeS002G010082P06LogP0 q11EdgeS002G010082P06LogP1 q11EdgeS002G010082P06LogP0_exact hBridge19
theorem q11EdgeS002G010082P06LogP2_exact : (q11EdgeS002G010082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G010082P06LogP2 := by
  have hBridge1 : q11EdgeS002G010082P06LogP2 = N3.frac (88519588704053893901508476104046560189041) (22658929092199521592033038051184818748007106779761) := rfl
  have hBridge2 : q11EdgeS002G010082P06LogP1 = N3.frac (297522417145420983321) (4760139608477835557612569) := rfl
  have hBridge3 : q11EdgeS002G010082P06LogY = N3.frac (-17248838139) (2181774417413) := rfl
  have hInt4 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17248838139 : Int) * (-17248838139 : Int) * (4760139608477835557612569 : Int) = (297522417145420983321 : Int) * 2181774417413 * 2181774417413 := rfl
  have hBridge8 : (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) = N3.frac (297522417145420983321) (4760139608477835557612569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P06LogY ^ 2) = (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) := pow_two q11EdgeS002G010082P06LogY
  have hBridge10 : (q11EdgeS002G010082P06LogY ^ 2) = N3.frac (297522417145420983321) (4760139608477835557612569) := hBridge9.trans hBridge8
  have hInt11 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22658929092199521592033038051184818748007106779761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (297522417145420983321 : Int) * (297522417145420983321 : Int) * (22658929092199521592033038051184818748007106779761 : Int) = (88519588704053893901508476104046560189041 : Int) * 4760139608477835557612569 * 4760139608477835557612569 := rfl
  have hBridge15 : (q11EdgeS002G010082P06LogP1 * (q11EdgeS002G010082P06LogY ^ 2)) = N3.frac (88519588704053893901508476104046560189041) (22658929092199521592033038051184818748007106779761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22658929092199521592033038051184818748007106779761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22658929092199521592033038051184818748007106779761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88519588704053893901508476104046560189041 : Int) * 22658929092199521592033038051184818748007106779761 = (88519588704053893901508476104046560189041 : Int) * 22658929092199521592033038051184818748007106779761 := rfl
  have hBridge19 : (q11EdgeS002G010082P06LogP1 * (q11EdgeS002G010082P06LogY ^ 2)) = q11EdgeS002G010082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P06LogY ^ 2) 1 q11EdgeS002G010082P06LogP1 q11EdgeS002G010082P06LogP2 q11EdgeS002G010082P06LogP1_exact hBridge19
theorem q11EdgeS002G010082P06LogP3_exact : (q11EdgeS002G010082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G010082P06LogP3 := by
  have hBridge1 : q11EdgeS002G010082P06LogP3 = N3.frac (26336561995948617844352363066599043788246137121954953867985161) (107859665857469668586562501962158189292389778510199920617401539154848416009) := rfl
  have hBridge2 : q11EdgeS002G010082P06LogP2 = N3.frac (88519588704053893901508476104046560189041) (22658929092199521592033038051184818748007106779761) := rfl
  have hBridge3 : q11EdgeS002G010082P06LogY = N3.frac (-17248838139) (2181774417413) := rfl
  have hInt4 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17248838139 : Int) * (-17248838139 : Int) * (4760139608477835557612569 : Int) = (297522417145420983321 : Int) * 2181774417413 * 2181774417413 := rfl
  have hBridge8 : (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) = N3.frac (297522417145420983321) (4760139608477835557612569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P06LogY ^ 2) = (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) := pow_two q11EdgeS002G010082P06LogY
  have hBridge10 : (q11EdgeS002G010082P06LogY ^ 2) = N3.frac (297522417145420983321) (4760139608477835557612569) := hBridge9.trans hBridge8
  have hInt11 : (22658929092199521592033038051184818748007106779761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (107859665857469668586562501962158189292389778510199920617401539154848416009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88519588704053893901508476104046560189041 : Int) * (297522417145420983321 : Int) * (107859665857469668586562501962158189292389778510199920617401539154848416009 : Int) = (26336561995948617844352363066599043788246137121954953867985161 : Int) * 22658929092199521592033038051184818748007106779761 * 4760139608477835557612569 := rfl
  have hBridge15 : (q11EdgeS002G010082P06LogP2 * (q11EdgeS002G010082P06LogY ^ 2)) = N3.frac (26336561995948617844352363066599043788246137121954953867985161) (107859665857469668586562501962158189292389778510199920617401539154848416009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (107859665857469668586562501962158189292389778510199920617401539154848416009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (107859665857469668586562501962158189292389778510199920617401539154848416009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26336561995948617844352363066599043788246137121954953867985161 : Int) * 107859665857469668586562501962158189292389778510199920617401539154848416009 = (26336561995948617844352363066599043788246137121954953867985161 : Int) * 107859665857469668586562501962158189292389778510199920617401539154848416009 := rfl
  have hBridge19 : (q11EdgeS002G010082P06LogP2 * (q11EdgeS002G010082P06LogY ^ 2)) = q11EdgeS002G010082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P06LogY ^ 2) 2 q11EdgeS002G010082P06LogP2 q11EdgeS002G010082P06LogP3 q11EdgeS002G010082P06LogP2_exact hBridge19
theorem q11EdgeS002G010082P06LogP4_exact : (q11EdgeS002G010082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G010082P06LogP4 := by
  have hBridge1 : q11EdgeS002G010082P06LogP4 = N3.frac (7835717584334865731606371284352647441322662866362551802180934310203731533656499681) (513427067605325835676438931511956747269069534227847659661526804052943293807897530024774571359217121) := rfl
  have hBridge2 : q11EdgeS002G010082P06LogP3 = N3.frac (26336561995948617844352363066599043788246137121954953867985161) (107859665857469668586562501962158189292389778510199920617401539154848416009) := rfl
  have hBridge3 : q11EdgeS002G010082P06LogY = N3.frac (-17248838139) (2181774417413) := rfl
  have hInt4 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17248838139 : Int) * (-17248838139 : Int) * (4760139608477835557612569 : Int) = (297522417145420983321 : Int) * 2181774417413 * 2181774417413 := rfl
  have hBridge8 : (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) = N3.frac (297522417145420983321) (4760139608477835557612569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P06LogY ^ 2) = (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) := pow_two q11EdgeS002G010082P06LogY
  have hBridge10 : (q11EdgeS002G010082P06LogY ^ 2) = N3.frac (297522417145420983321) (4760139608477835557612569) := hBridge9.trans hBridge8
  have hInt11 : (107859665857469668586562501962158189292389778510199920617401539154848416009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (513427067605325835676438931511956747269069534227847659661526804052943293807897530024774571359217121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26336561995948617844352363066599043788246137121954953867985161 : Int) * (297522417145420983321 : Int) * (513427067605325835676438931511956747269069534227847659661526804052943293807897530024774571359217121 : Int) = (7835717584334865731606371284352647441322662866362551802180934310203731533656499681 : Int) * 107859665857469668586562501962158189292389778510199920617401539154848416009 * 4760139608477835557612569 := rfl
  have hBridge15 : (q11EdgeS002G010082P06LogP3 * (q11EdgeS002G010082P06LogY ^ 2)) = N3.frac (7835717584334865731606371284352647441322662866362551802180934310203731533656499681) (513427067605325835676438931511956747269069534227847659661526804052943293807897530024774571359217121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (513427067605325835676438931511956747269069534227847659661526804052943293807897530024774571359217121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (513427067605325835676438931511956747269069534227847659661526804052943293807897530024774571359217121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7835717584334865731606371284352647441322662866362551802180934310203731533656499681 : Int) * 513427067605325835676438931511956747269069534227847659661526804052943293807897530024774571359217121 = (7835717584334865731606371284352647441322662866362551802180934310203731533656499681 : Int) * 513427067605325835676438931511956747269069534227847659661526804052943293807897530024774571359217121 := rfl
  have hBridge19 : (q11EdgeS002G010082P06LogP3 * (q11EdgeS002G010082P06LogY ^ 2)) = q11EdgeS002G010082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P06LogY ^ 2) 3 q11EdgeS002G010082P06LogP3 q11EdgeS002G010082P06LogP4 q11EdgeS002G010082P06LogP3_exact hBridge19
theorem q11EdgeS002G010082P06LogP5_exact : (q11EdgeS002G010082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G010082P06LogP5 := by
  have hBridge1 : q11EdgeS002G010082P06LogP5 = N3.frac (2331301635760188345977627797554698528170364024723110693341192144853994108060932116318672567253942820601) (2443984520572738931291693462516133148708324947512661243822298420604000806749224004994317446201154176718442462499915669593849) := rfl
  have hBridge2 : q11EdgeS002G010082P06LogP4 = N3.frac (7835717584334865731606371284352647441322662866362551802180934310203731533656499681) (513427067605325835676438931511956747269069534227847659661526804052943293807897530024774571359217121) := rfl
  have hBridge3 : q11EdgeS002G010082P06LogY = N3.frac (-17248838139) (2181774417413) := rfl
  have hInt4 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17248838139 : Int) * (-17248838139 : Int) * (4760139608477835557612569 : Int) = (297522417145420983321 : Int) * 2181774417413 * 2181774417413 := rfl
  have hBridge8 : (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) = N3.frac (297522417145420983321) (4760139608477835557612569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P06LogY ^ 2) = (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) := pow_two q11EdgeS002G010082P06LogY
  have hBridge10 : (q11EdgeS002G010082P06LogY ^ 2) = N3.frac (297522417145420983321) (4760139608477835557612569) := hBridge9.trans hBridge8
  have hInt11 : (513427067605325835676438931511956747269069534227847659661526804052943293807897530024774571359217121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2443984520572738931291693462516133148708324947512661243822298420604000806749224004994317446201154176718442462499915669593849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7835717584334865731606371284352647441322662866362551802180934310203731533656499681 : Int) * (297522417145420983321 : Int) * (2443984520572738931291693462516133148708324947512661243822298420604000806749224004994317446201154176718442462499915669593849 : Int) = (2331301635760188345977627797554698528170364024723110693341192144853994108060932116318672567253942820601 : Int) * 513427067605325835676438931511956747269069534227847659661526804052943293807897530024774571359217121 * 4760139608477835557612569 := rfl
  have hBridge15 : (q11EdgeS002G010082P06LogP4 * (q11EdgeS002G010082P06LogY ^ 2)) = N3.frac (2331301635760188345977627797554698528170364024723110693341192144853994108060932116318672567253942820601) (2443984520572738931291693462516133148708324947512661243822298420604000806749224004994317446201154176718442462499915669593849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2443984520572738931291693462516133148708324947512661243822298420604000806749224004994317446201154176718442462499915669593849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2443984520572738931291693462516133148708324947512661243822298420604000806749224004994317446201154176718442462499915669593849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2331301635760188345977627797554698528170364024723110693341192144853994108060932116318672567253942820601 : Int) * 2443984520572738931291693462516133148708324947512661243822298420604000806749224004994317446201154176718442462499915669593849 = (2331301635760188345977627797554698528170364024723110693341192144853994108060932116318672567253942820601 : Int) * 2443984520572738931291693462516133148708324947512661243822298420604000806749224004994317446201154176718442462499915669593849 := rfl
  have hBridge19 : (q11EdgeS002G010082P06LogP4 * (q11EdgeS002G010082P06LogY ^ 2)) = q11EdgeS002G010082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P06LogY ^ 2) 4 q11EdgeS002G010082P06LogP4 q11EdgeS002G010082P06LogP5 q11EdgeS002G010082P06LogP4_exact hBridge19
theorem q11EdgeS002G010082P06LogP6_exact : (q11EdgeS002G010082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G010082P06LogP6 := by
  have hBridge1 : q11EdgeS002G010082P06LogP6 = N3.frac (693614497766445045360598416871091785194937071655713404727175204377980687793116599688617685379879036088502782303105716195921) (11633707518885008138069542472349781929705328099228791316807886180279971683767449432570277272521318990167799513592031474612860295315707642496327488081) := rfl
  have hBridge2 : q11EdgeS002G010082P06LogP5 = N3.frac (2331301635760188345977627797554698528170364024723110693341192144853994108060932116318672567253942820601) (2443984520572738931291693462516133148708324947512661243822298420604000806749224004994317446201154176718442462499915669593849) := rfl
  have hBridge3 : q11EdgeS002G010082P06LogY = N3.frac (-17248838139) (2181774417413) := rfl
  have hInt4 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17248838139 : Int) * (-17248838139 : Int) * (4760139608477835557612569 : Int) = (297522417145420983321 : Int) * 2181774417413 * 2181774417413 := rfl
  have hBridge8 : (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) = N3.frac (297522417145420983321) (4760139608477835557612569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P06LogY ^ 2) = (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) := pow_two q11EdgeS002G010082P06LogY
  have hBridge10 : (q11EdgeS002G010082P06LogY ^ 2) = N3.frac (297522417145420983321) (4760139608477835557612569) := hBridge9.trans hBridge8
  have hInt11 : (2443984520572738931291693462516133148708324947512661243822298420604000806749224004994317446201154176718442462499915669593849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11633707518885008138069542472349781929705328099228791316807886180279971683767449432570277272521318990167799513592031474612860295315707642496327488081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2331301635760188345977627797554698528170364024723110693341192144853994108060932116318672567253942820601 : Int) * (297522417145420983321 : Int) * (11633707518885008138069542472349781929705328099228791316807886180279971683767449432570277272521318990167799513592031474612860295315707642496327488081 : Int) = (693614497766445045360598416871091785194937071655713404727175204377980687793116599688617685379879036088502782303105716195921 : Int) * 2443984520572738931291693462516133148708324947512661243822298420604000806749224004994317446201154176718442462499915669593849 * 4760139608477835557612569 := rfl
  have hBridge15 : (q11EdgeS002G010082P06LogP5 * (q11EdgeS002G010082P06LogY ^ 2)) = N3.frac (693614497766445045360598416871091785194937071655713404727175204377980687793116599688617685379879036088502782303105716195921) (11633707518885008138069542472349781929705328099228791316807886180279971683767449432570277272521318990167799513592031474612860295315707642496327488081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11633707518885008138069542472349781929705328099228791316807886180279971683767449432570277272521318990167799513592031474612860295315707642496327488081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11633707518885008138069542472349781929705328099228791316807886180279971683767449432570277272521318990167799513592031474612860295315707642496327488081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (693614497766445045360598416871091785194937071655713404727175204377980687793116599688617685379879036088502782303105716195921 : Int) * 11633707518885008138069542472349781929705328099228791316807886180279971683767449432570277272521318990167799513592031474612860295315707642496327488081 = (693614497766445045360598416871091785194937071655713404727175204377980687793116599688617685379879036088502782303105716195921 : Int) * 11633707518885008138069542472349781929705328099228791316807886180279971683767449432570277272521318990167799513592031474612860295315707642496327488081 := rfl
  have hBridge19 : (q11EdgeS002G010082P06LogP5 * (q11EdgeS002G010082P06LogY ^ 2)) = q11EdgeS002G010082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P06LogY ^ 2) 5 q11EdgeS002G010082P06LogP5 q11EdgeS002G010082P06LogP6 q11EdgeS002G010082P06LogP5_exact hBridge19
def q11EdgeS002G010082P06LogPositive : QI := ⟨((23273056789 : Rat) / 34359738368), ((372368908625 : Rat) / 549755813888)⟩
theorem q11EdgeS002G010082P06LogPositive_exact : logPos q11EdgeS002G010082P06LogArgument q11EdgeS002G010082P06LogK = q11EdgeS002G010082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G010082P06LogArgument q11EdgeS002G010082P06LogK q11EdgeS002G010082P06LogDown q11EdgeS002G010082P06LogUp q11EdgeS002G010082P06LogY q11EdgeS002G010082P06LogH0 q11EdgeS002G010082P06LogP6 q11EdgeS002G010082P06LogPositive
    q11EdgeS002G010082P06LogDown_exact q11EdgeS002G010082P06LogUp_exact q11EdgeS002G010082P06LogY_exact q11EdgeS002G010082P06LogH0_exact q11EdgeS002G010082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P06LogDown = N3.frac (1082262789637) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G010082P06LogUp = N3.frac (541131394819) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G010082P06LogY = N3.frac (-17248838139) (2181774417413) := rfl
  have hBridge7 : q11EdgeS002G010082P06LogH0 = N3.frac (940953644850356359985792466040200826809640175569238857906803789030124458228089004609882992694101390172569270780319924785151148) (940934040420504488547301983068711262252705104792374578871584891932540310598451241922812216787444358036600348062467532793631865) := rfl
  have hBridge8 : q11EdgeS002G010082P06LogP6 = N3.frac (693614497766445045360598416871091785194937071655713404727175204377980687793116599688617685379879036088502782303105716195921) (11633707518885008138069542472349781929705328099228791316807886180279971683767449432570277272521318990167799513592031474612860295315707642496327488081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1082262789637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1082262789636 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G010082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2181774417413 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2181774417412 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-17248838139 : Int) * 1 < (0 : Int) * 2181774417413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17248838138 rfl
  have hBridge16 : q11EdgeS002G010082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G010082P06LogY) = N3.frac (17248838139) (2181774417413) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-17248838139) (2181774417413))
  have hInt18 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (940934040420504488547301983068711262252705104792374578871584891932540310598451241922812216787444358036600348062467532793631865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2052905817862506374039841314802717104150107537991674161142423346536090699853074027726229946196025472708457508925103124692053634616767665245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-17248838139 : Int) * (940953644850356359985792466040200826809640175569238857906803789030124458228089004609882992694101390172569270780319924785151148 : Int) * (2052905817862506374039841314802717104150107537991674161142423346536090699853074027726229946196025472708457508925103124692053634616767665245 : Int) = (-16230357116325887729864150586373078328693455153225343247463678903812520575001373983801496580709474419141532629455000609255726502502033572 : Int) * 2181774417413 * 940934040420504488547301983068711262252705104792374578871584891932540310598451241922812216787444358036600348062467532793631865 := rfl
  have hBridge22 : (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogH0) = N3.frac (-16230357116325887729864150586373078328693455153225343247463678903812520575001373983801496580709474419141532629455000609255726502502033572) (2052905817862506374039841314802717104150107537991674161142423346536090699853074027726229946196025472708457508925103124692053634616767665245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2052905817862506374039841314802717104150107537991674161142423346536090699853074027726229946196025472708457508925103124692053634616767665245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2052905817862506374039841314802717104150107537991674161142423346536090699853074027726229946196025472708457508925103124692053634616767665245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16230357116325887729864150586373078328693455153225343247463678903812520575001373983801496580709474419141532629455000609255726502502033572 : Int) * (2052905817862506374039841314802717104150107537991674161142423346536090699853074027726229946196025472708457508925103124692053634616767665245 : Int) = (-32460714232651775459728301172746156657386910306450686494927357807625041150002747967602993161418948838283065258910001218511453005004067144 : Int) * 1 * 2052905817862506374039841314802717104150107537991674161142423346536090699853074027726229946196025472708457508925103124692053634616767665245 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogH0)) = N3.frac (-32460714232651775459728301172746156657386910306450686494927357807625041150002747967602993161418948838283065258910001218511453005004067144) (2052905817862506374039841314802717104150107537991674161142423346536090699853074027726229946196025472708457508925103124692053634616767665245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11633707518885008138069542472349781929705328099228791316807886180279971683767449432570277272521318990167799513592031474612860295315707642496327488081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25382125444368576325776439894090405130840437132456914829824678985824349109583863654718954123435075373395684258879439245482632570529987174615256586299981476354453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17248838139 : Int) * (693614497766445045360598416871091785194937071655713404727175204377980687793116599688617685379879036088502782303105716195921 : Int) * (25382125444368576325776439894090405130840437132456914829824678985824349109583863654718954123435075373395684258879439245482632570529987174615256586299981476354453 : Int) = (11964044202837187612863474980789109031040026111280045252711642555010033059411361346383024255770360220889924170797424135669112141031019 : Int) * 2181774417413 * 11633707518885008138069542472349781929705328099228791316807886180279971683767449432570277272521318990167799513592031474612860295315707642496327488081 := rfl
  have hBridge32 : ((-q11EdgeS002G010082P06LogY) * q11EdgeS002G010082P06LogP6) = N3.frac (11964044202837187612863474980789109031040026111280045252711642555010033059411361346383024255770360220889924170797424135669112141031019) (25382125444368576325776439894090405130840437132456914829824678985824349109583863654718954123435075373395684258879439245482632570529987174615256586299981476354453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2181774417413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-17248838139 : Int) * (-17248838139 : Int) * (4760139608477835557612569 : Int) = (297522417145420983321 : Int) * 2181774417413 * 2181774417413 := rfl
  have hBridge37 : (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) = N3.frac (297522417145420983321) (4760139608477835557612569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G010082P06LogY ^ 2) = (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogY) := pow_two q11EdgeS002G010082P06LogY
  have hBridge39 : (q11EdgeS002G010082P06LogY ^ 2) = N3.frac (297522417145420983321) (4760139608477835557612569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4760139608477835557612569 - (297522417145420983321 : Int) * 1) * (4760139608477835557612569 : Int) = (4759842086060690136629248 : Int) * 1 * 4760139608477835557612569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G010082P06LogY ^ 2)) = N3.frac (4759842086060690136629248) (4760139608477835557612569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25382125444368576325776439894090405130840437132456914829824678985824349109583863654718954123435075373395684258879439245482632570529987174615256586299981476354453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4760139608477835557612569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25380538988521557234210774421244776387406090656197378994940361622454678965961698319710130980465655695912583555601360223420986682716483632539017672803774917246976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4759842086060690136629248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (11964044202837187612863474980789109031040026111280045252711642555010033059411361346383024255770360220889924170797424135669112141031019 : Int) * 4760139608477835557612569 * (25380538988521557234210774421244776387406090656197378994940361622454678965961698319710130980465655695912583555601360223420986682716483632539017672803774917246976 : Int) = (11964044202837187612863474980789109031040026111280045252711642555010033059411361346383024255770360220889924170797424135669112141031019 : Int) * 25382125444368576325776439894090405130840437132456914829824678985824349109583863654718954123435075373395684258879439245482632570529987174615256586299981476354453 * (4759842086060690136629248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G010082P06LogY) * q11EdgeS002G010082P06LogP6) / ((1 : Rat) - (q11EdgeS002G010082P06LogY ^ 2))) = N3.frac (11964044202837187612863474980789109031040026111280045252711642555010033059411361346383024255770360220889924170797424135669112141031019) (25380538988521557234210774421244776387406090656197378994940361622454678965961698319710130980465655695912583555601360223420986682716483632539017672803774917246976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25380538988521557234210774421244776387406090656197378994940361622454678965961698319710130980465655695912583555601360223420986682716483632539017672803774917246976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12690269494260778617105387210622388193703045328098689497470180811227339482980849159855065490232827847956291777800680111710493341358241816269508836401887458623488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (11964044202837187612863474980789109031040026111280045252711642555010033059411361346383024255770360220889924170797424135669112141031019 : Int) * (12690269494260778617105387210622388193703045328098689497470180811227339482980849159855065490232827847956291777800680111710493341358241816269508836401887458623488 : Int) = (11964044202837187612863474980789109031040026111280045252711642555010033059411361346383024255770360220889924170797424135669112141031019 : Int) * 1 * 25380538988521557234210774421244776387406090656197378994940361622454678965961698319710130980465655695912583555601360223420986682716483632539017672803774917246976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G010082P06LogY) * q11EdgeS002G010082P06LogP6) / ((1 : Rat) - (q11EdgeS002G010082P06LogY ^ 2)))) = N3.frac (11964044202837187612863474980789109031040026111280045252711642555010033059411361346383024255770360220889924170797424135669112141031019) (12690269494260778617105387210622388193703045328098689497470180811227339482980849159855065490232827847956291777800680111710493341358241816269508836401887458623488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G010082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G010082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G010082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G010082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((541131394819 : Int) * 1099511627776 - (1082262789637 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G010082P06LogUp - q11EdgeS002G010082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1082262789637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1082262789637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1082262789637 : Int) = (1 : Int) * 1099511627776 * (1082262789637 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G010082P06LogUp - q11EdgeS002G010082P06LogDown) / q11EdgeS002G010082P06LogDown) = N3.frac (1) (1082262789637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2052905817862506374039841314802717104150107537991674161142423346536090699853074027726229946196025472708457508925103124692053634616767665245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12690269494260778617105387210622388193703045328098689497470180811227339482980849159855065490232827847956291777800680111710493341358241816269508836401887458623488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4885753755290399767585574076089619454575672451317995456526019612322525700947626926544200213739638721463172334453261843008539936422923099263760902014726671570042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-32460714232651775459728301172746156657386910306450686494927357807625041150002747967602993161418948838283065258910001218511453005004067144 : Int) * 12690269494260778617105387210622388193703045328098689497470180811227339482980849159855065490232827847956291777800680111710493341358241816269508836401887458623488 - (11964044202837187612863474980789109031040026111280045252711642555010033059411361346383024255770360220889924170797424135669112141031019 : Int) * 2052905817862506374039841314802717104150107537991674161142423346536090699853074027726229946196025472708457508925103124692053634616767665245) * (4885753755290399767585574076089619454575672451317995456526019612322525700947626926544200213739638721463172334453261843008539936422923099263760902014726671570042880 : Int) = (-77253936874082580698849693331197193181459899082194580322613354741759227244962619504972081907551019153590306457090989592505765902610682577187403572615819710056171 : Int) * 2052905817862506374039841314802717104150107537991674161142423346536090699853074027726229946196025472708457508925103124692053634616767665245 * 12690269494260778617105387210622388193703045328098689497470180811227339482980849159855065490232827847956291777800680111710493341358241816269508836401887458623488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P06LogY) * q11EdgeS002G010082P06LogP6) / ((1 : Rat) - (q11EdgeS002G010082P06LogY ^ 2))))) = N3.frac (-77253936874082580698849693331197193181459899082194580322613354741759227244962619504972081907551019153590306457090989592505765902610682577187403572615819710056171) (4885753755290399767585574076089619454575672451317995456526019612322525700947626926544200213739638721463172334453261843008539936422923099263760902014726671570042880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G010082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4885753755290399767585574076089619454575672451317995456526019612322525700947626926544200213739638721463172334453261843008539936422923099263760902014726671570042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (465941787270584084280545623406373925645415539867209954884149514419796533674967472700519582151378509661023362584425148297170632974903402258277979089234034688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-77253936874082580698849693331197193181459899082194580322613354741759227244962619504972081907551019153590306457090989592505765902610682577187403572615819710056171 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4885753755290399767585574076089619454575672451317995456526019612322525700947626926544200213739638721463172334453261843008539936422923099263760902014726671570042880) * (465941787270584084280545623406373925645415539867209954884149514419796533674967472700519582151378509661023362584425148297170632974903402258277979089234034688000000000000000000000 : Int) = (315598726607858943702421091531921112260091917425796407777338750031371587426925215905881997213091824918427716216153584525708419719186241522606251224707745965313755851178035510021 : Int) * 4885753755290399767585574076089619454575672451317995456526019612322525700947626926544200213739638721463172334453261843008539936422923099263760902014726671570042880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P06LogY) * q11EdgeS002G010082P06LogP6) / ((1 : Rat) - (q11EdgeS002G010082P06LogY ^ 2))))) + ((q11EdgeS002G010082P06LogK : Rat) * L2.lo)) = N3.frac (315598726607858943702421091531921112260091917425796407777338750031371587426925215905881997213091824918427716216153584525708419719186241522606251224707745965313755851178035510021) (465941787270584084280545623406373925645415539867209954884149514419796533674967472700519582151378509661023362584425148297170632974903402258277979089234034688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2052905817862506374039841314802717104150107537991674161142423346536090699853074027726229946196025472708457508925103124692053634616767665245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12690269494260778617105387210622388193703045328098689497470180811227339482980849159855065490232827847956291777800680111710493341358241816269508836401887458623488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4885753755290399767585574076089619454575672451317995456526019612322525700947626926544200213739638721463172334453261843008539936422923099263760902014726671570042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-32460714232651775459728301172746156657386910306450686494927357807625041150002747967602993161418948838283065258910001218511453005004067144 : Int) * 12690269494260778617105387210622388193703045328098689497470180811227339482980849159855065490232827847956291777800680111710493341358241816269508836401887458623488 + (11964044202837187612863474980789109031040026111280045252711642555010033059411361346383024255770360220889924170797424135669112141031019 : Int) * 2052905817862506374039841314802717104150107537991674161142423346536090699853074027726229946196025472708457508925103124692053634616767665245) * (4885753755290399767585574076089619454575672451317995456526019612322525700947626926544200213739638721463172334453261843008539936422923099263760902014726671570042880 : Int) = (-77253936874082580698849684118883156996825437177318845114999400840939121559327774917007314549825563406842069742162312649328395817369071063170819107399471116171541 : Int) * 2052905817862506374039841314802717104150107537991674161142423346536090699853074027726229946196025472708457508925103124692053634616767665245 * 12690269494260778617105387210622388193703045328098689497470180811227339482980849159855065490232827847956291777800680111710493341358241816269508836401887458623488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P06LogY) * q11EdgeS002G010082P06LogP6) / ((1 : Rat) - (q11EdgeS002G010082P06LogY ^ 2))))) = N3.frac (-77253936874082580698849684118883156996825437177318845114999400840939121559327774917007314549825563406842069742162312649328395817369071063170819107399471116171541) (4885753755290399767585574076089619454575672451317995456526019612322525700947626926544200213739638721463172334453261843008539936422923099263760902014726671570042880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4885753755290399767585574076089619454575672451317995456526019612322525700947626926544200213739638721463172334453261843008539936422923099263760902014726671570042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1082262789637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4885753755290399767585574076089619454575672451317995456526019612322525700947626926544200213739638721463172334453261843008539936422923099263760902014726671570042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-77253936874082580698849684118883156996825437177318845114999400840939121559327774917007314549825563406842069742162312649328395817369071063170819107399471116171541 : Int) * 1082262789637 + (1 : Int) * 4885753755290399767585574076089619454575672451317995456526019612322525700947626926544200213739638721463172334453261843008539936422923099263760902014726671570042880) * (4885753755290399767585574076089619454575672451317995456526019612322525700947626926544200213739638721463172334453261843008539936422923099263760902014726671570042880 : Int) = (-77253936869568193063912034198323714130594494122335401786714054003232911116289370083953257613300172118374732008803840691087655447971423482111260392285205092481301 : Int) * 4885753755290399767585574076089619454575672451317995456526019612322525700947626926544200213739638721463172334453261843008539936422923099263760902014726671570042880 * 1082262789637 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P06LogY) * q11EdgeS002G010082P06LogP6) / ((1 : Rat) - (q11EdgeS002G010082P06LogY ^ 2))))) + ((q11EdgeS002G010082P06LogUp - q11EdgeS002G010082P06LogDown) / q11EdgeS002G010082P06LogDown)) = N3.frac (-77253936869568193063912034198323714130594494122335401786714054003232911116289370083953257613300172118374732008803840691087655447971423482111260392285205092481301) (4885753755290399767585574076089619454575672451317995456526019612322525700947626926544200213739638721463172334453261843008539936422923099263760902014726671570042880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G010082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4885753755290399767585574076089619454575672451317995456526019612322525700947626926544200213739638721463172334453261843008539936422923099263760902014726671570042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (465941787270584084280545623406373925645415539867209954884149514419796533674967472700519582151378509661023362584425148297170632974903402258277979089234034688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-77253936869568193063912034198323714130594494122335401786714054003232911116289370083953257613300172118374732008803840691087655447971423482111260392285205092481301 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4885753755290399767585574076089619454575672451317995456526019612322525700947626926544200213739638721463172334453261843008539936422923099263760902014726671570042880) * (465941787270584084280545623406373925645415539867209954884149514419796533674967472700519582151378509661023362584425148297170632974903402258277979089234034688000000000000000000000 : Int) = (315598726608289469257061233294479465571482887563959859734133009406928944412513219925937896832690068055955160546562328157346115297674831852547493739962104039200496621710140638459 : Int) * 4885753755290399767585574076089619454575672451317995456526019612322525700947626926544200213739638721463172334453261843008539936422923099263760902014726671570042880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P06LogY) * q11EdgeS002G010082P06LogP6) / ((1 : Rat) - (q11EdgeS002G010082P06LogY ^ 2))))) + ((q11EdgeS002G010082P06LogUp - q11EdgeS002G010082P06LogDown) / q11EdgeS002G010082P06LogDown)) + ((q11EdgeS002G010082P06LogK : Rat) * L2.hi)) = N3.frac (315598726608289469257061233294479465571482887563959859734133009406928944412513219925937896832690068055955160546562328157346115297674831852547493739962104039200496621710140638459) (465941787270584084280545623406373925645415539867209954884149514419796533674967472700519582151378509661023362584425148297170632974903402258277979089234034688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (465941787270584084280545623406373925645415539867209954884149514419796533674967472700519582151378509661023362584425148297170632974903402258277979089234034688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (744737817248 : Int) * 465941787270584084280545623406373925645415539867209954884149514419796533674967472700519582151378509661023362584425148297170632974903402258277979089234034688000000000000000000000 ≤ (315598726607858943702421091531921112260091917425796407777338750031371587426925215905881997213091824918427716216153584525708419719186241522606251224707745965313755851178035510021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113047539306542456314935729846275633572922440277129130476173508323836074912579561841836754613037242359162123805308229054988673145423899850865306424587431869006230801120069943296 rfl
  have hInt115 : (315598726607858943702421091531921112260091917425796407777338750031371587426925215905881997213091824918427716216153584525708419719186241522606251224707745965313755851178035510021 : Int) * 1099511627776 < ((744737817248 : Int)+1) * 465941787270584084280545623406373925645415539867209954884149514419796533674967472700519582151378509661023362584425148297170632974903402258277979089234034688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 352894247964041627965609893560098292072493099590080824407976006095960458762387910858682827538341267301861238779116919242181959829479502407412672664646602818993769198879930056703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P06LogY) * q11EdgeS002G010082P06LogP6) / ((1 : Rat) - (q11EdgeS002G010082P06LogY ^ 2))))) + ((q11EdgeS002G010082P06LogK : Rat) * L2.lo))) = N3.frac (744737817248) 1099511627776 := root129_rdn_cert (744737817248 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (465941787270584084280545623406373925645415539867209954884149514419796533674967472700519582151378509661023362584425148297170632974903402258277979089234034688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((744737817250 : Int)-1) * 465941787270584084280545623406373925645415539867209954884149514419796533674967472700519582151378509661023362584425148297170632974903402258277979089234034688000000000000000000000 < (315598726608289469257061233294479465571482887563959859734133009406928944412513219925937896832690068055955160546562328157346115297674831852547493739962104039200496621710140638459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120473605417505871296322846033507087287411580575947724343442880380230413828106030397840675754280480299078847065919478943365963687828965975883083832531820852105634237942998237183 rfl
  have hInt119 : (315598726608289469257061233294479465571482887563959859734133009406928944412513219925937896832690068055955160546562328157346115297674831852547493739962104039200496621710140638459 : Int) * 1099511627776 ≤ (744737817250 : Int) * 465941787270584084280545623406373925645415539867209954884149514419796533674967472700519582151378509661023362584425148297170632974903402258277979089234034688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345468181853078212984222777372866838358003959291262230540706634039566119846861442302678906397098029361944515518505669353804669287074436282394895256702213835894365762057001762816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P06LogY) * q11EdgeS002G010082P06LogP6) / ((1 : Rat) - (q11EdgeS002G010082P06LogY ^ 2))))) + ((q11EdgeS002G010082P06LogUp - q11EdgeS002G010082P06LogDown) / q11EdgeS002G010082P06LogDown)) + ((q11EdgeS002G010082P06LogK : Rat) * L2.hi))) = N3.frac (744737817250) 1099511627776 := root129_rup_cert (744737817250 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G010082P06LogPositive.lo = N3.frac (23273056789) (34359738368) := rfl
  have hBridge122 : q11EdgeS002G010082P06LogPositive.hi = N3.frac (372368908625) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (744737817248 : Int) * 34359738368 = (23273056789 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P06LogY) * q11EdgeS002G010082P06LogP6) / ((1 : Rat) - (q11EdgeS002G010082P06LogY ^ 2))))) + ((q11EdgeS002G010082P06LogK : Rat) * L2.lo))) = q11EdgeS002G010082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (744737817250 : Int) * 549755813888 = (372368908625 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G010082P06LogY * q11EdgeS002G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P06LogY) * q11EdgeS002G010082P06LogP6) / ((1 : Rat) - (q11EdgeS002G010082P06LogY ^ 2))))) + ((q11EdgeS002G010082P06LogUp - q11EdgeS002G010082P06LogDown) / q11EdgeS002G010082P06LogDown)) + ((q11EdgeS002G010082P06LogK : Rat) * L2.hi))) = q11EdgeS002G010082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G010082P06LogValue : QI := ⟨((23273056789 : Rat) / 34359738368), ((372368908625 : Rat) / 549755813888)⟩
theorem q11EdgeS002G010082P06LogValue_exact : logI q11EdgeS002G010082P06LogArgument = q11EdgeS002G010082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G010082P06LogArgument q11EdgeS002G010082P06LogK q11EdgeS002G010082P06LogPositive q11EdgeS002G010082P06LogValue q11EdgeS002G010082P06LogK_exact q11EdgeS002G010082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P06LogArgument = N3.frac (127212912219177805845774924502132473441) (64620200161885910767461520986025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64620200161885910767461520986025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64620200161885910767461520986024999999 rfl
  have hInt7 : (0 : Int) * 64620200161885910767461520986025000000 < (127212912219177805845774924502132473441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127212912219177805845774924502132473440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G010082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082P06LogPositive.lo = N3.frac (23273056789) (34359738368) := rfl
  have hBridge10 : q11EdgeS002G010082P06LogPositive.hi = N3.frac (372368908625) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G010082P06LogValue.lo = N3.frac (23273056789) (34359738368) := rfl
  have hBridge12 : q11EdgeS002G010082P06LogValue.hi = N3.frac (372368908625) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (23273056789 : Int) * 34359738368 = (23273056789 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS002G010082P06LogPositive.lo = q11EdgeS002G010082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (372368908625 : Int) * 549755813888 = (372368908625 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G010082P06LogPositive.hi = q11EdgeS002G010082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G010082P06AtanMagnitude : Rat := ((3735574284645160507 : Rat) / 424561878000000000)
def q11EdgeS002G010082P06AtanReduced : Rat := ((424561878000000000 : Rat) / 3735574284645160507)
def q11EdgeS002G010082P06AtanRatio : Rat := ((424561878000000000 : Rat) / 3735574284645160507)
def q11EdgeS002G010082P06AtanDown : Rat := ((62481788073 : Rat) / 549755813888)
def q11EdgeS002G010082P06AtanUp : Rat := ((124963576147 : Rat) / 1099511627776)
def q11EdgeS002G010082P06AtanIndex : Nat := 0
theorem q11EdgeS002G010082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G010082P06AtanArgument = q11EdgeS002G010082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G010082P06AtanArgument = N3.frac (3735574284645160507) (424561878000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (424561878000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424561877999999999 rfl
  have hInt5 : (0 : Int) * 424561878000000000 ≤ (3735574284645160507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3735574284645160507 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G010082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G010082P06AtanMagnitude = N3.frac (3735574284645160507) (424561878000000000) := rfl
  have hInt8 : (424561878000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (424561878000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3735574284645160507 : Int) * 424561878000000000 = (3735574284645160507 : Int) * 424561878000000000 := rfl
  have hBridge11 : q11EdgeS002G010082P06AtanArgument = q11EdgeS002G010082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G010082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G010082P06AtanMagnitude = q11EdgeS002G010082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G010082P06AtanMagnitude = N3.frac (3735574284645160507) (424561878000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (424561878000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424561877999999999 rfl
  have hInt5 : (1 : Int) * 424561878000000000 < (3735574284645160507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3311012406645160506 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G010082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (424561878000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3735574284645160507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3735574284645160507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 424561878000000000 * (3735574284645160507 : Int) = (424561878000000000 : Int) * 1 * (3735574284645160507 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G010082P06AtanMagnitude) = N3.frac (424561878000000000) (3735574284645160507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G010082P06AtanReduced = N3.frac (424561878000000000) (3735574284645160507) := rfl
  have hInt14 : (3735574284645160507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3735574284645160507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (424561878000000000 : Int) * 3735574284645160507 = (424561878000000000 : Int) * 3735574284645160507 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G010082P06AtanMagnitude) = q11EdgeS002G010082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G010082P06AtanIndex_exact : atIdx q11EdgeS002G010082P06AtanReduced = q11EdgeS002G010082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G010082P06AtanReduced = N3.frac (424561878000000000) (3735574284645160507) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3735574284645160507 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3735574284645160506 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (424561878000000000 : Int) * 8 < (1 : Int) * 3735574284645160507 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339079260645160506 rfl
  have hBridge13 : q11EdgeS002G010082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G010082P06AtanIndex]
theorem q11EdgeS002G010082P06AtanRatio_exact : (q11EdgeS002G010082P06AtanReduced - (q11EdgeS002G010082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G010082P06AtanReduced * ((q11EdgeS002G010082P06AtanIndex : Rat) / 4)) = q11EdgeS002G010082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G010082P06AtanReduced = N3.frac (424561878000000000) (3735574284645160507) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G010082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G010082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G010082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G010082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3735574284645160507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3735574284645160507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((424561878000000000 : Int) * 1 - (0 : Int) * 3735574284645160507) * (3735574284645160507 : Int) = (424561878000000000 : Int) * 3735574284645160507 * 1 := rfl
  have hBridge16 : (q11EdgeS002G010082P06AtanReduced - ((q11EdgeS002G010082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (424561878000000000) (3735574284645160507) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3735574284645160507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (424561878000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3735574284645160507 * 1 := rfl
  have hBridge22 : (q11EdgeS002G010082P06AtanReduced * ((q11EdgeS002G010082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G010082P06AtanReduced * ((q11EdgeS002G010082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3735574284645160507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3735574284645160507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (424561878000000000 : Int) * 1 * (3735574284645160507 : Int) = (424561878000000000 : Int) * 3735574284645160507 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082P06AtanReduced - ((q11EdgeS002G010082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082P06AtanReduced * ((q11EdgeS002G010082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (424561878000000000) (3735574284645160507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G010082P06AtanRatio = N3.frac (424561878000000000) (3735574284645160507) := rfl
  have hInt35 : (3735574284645160507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3735574284645160507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (424561878000000000 : Int) * 3735574284645160507 = (424561878000000000 : Int) * 3735574284645160507 := rfl
  have hBridge38 : ((q11EdgeS002G010082P06AtanReduced - ((q11EdgeS002G010082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082P06AtanReduced * ((q11EdgeS002G010082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G010082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G010082P06AtanDown_exact : rdn q11EdgeS002G010082P06AtanRatio = q11EdgeS002G010082P06AtanDown := by
  have hBridge1 : q11EdgeS002G010082P06AtanRatio = N3.frac (424561878000000000) (3735574284645160507) := rfl
  have hInt2 : 0 < (3735574284645160507 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (124963576146 : Int) * 3735574284645160507 ≤ (424561878000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3120529721113533978 rfl
  have hInt4 : (424561878000000000 : Int) * 1099511627776 < ((124963576146 : Int)+1) * 3735574284645160507 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615044563531626528 rfl
  have hBridge5 : (rdn q11EdgeS002G010082P06AtanRatio) = N3.frac (124963576146) 1099511627776 := root129_rdn_cert (124963576146 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082P06AtanDown = N3.frac (62481788073) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124963576146 : Int) * 549755813888 = (62481788073 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G010082P06AtanRatio) = q11EdgeS002G010082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G010082P06AtanUp_exact : rup q11EdgeS002G010082P06AtanRatio = q11EdgeS002G010082P06AtanUp := by
  have hBridge1 : q11EdgeS002G010082P06AtanRatio = N3.frac (424561878000000000) (3735574284645160507) := rfl
  have hInt2 : 0 < (3735574284645160507 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((124963576147 : Int)-1) * 3735574284645160507 < (424561878000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3120529721113533977 rfl
  have hInt4 : (424561878000000000 : Int) * 1099511627776 ≤ (124963576147 : Int) * 3735574284645160507 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 615044563531626529 rfl
  have hBridge5 : (rup q11EdgeS002G010082P06AtanRatio) = N3.frac (124963576147) 1099511627776 := root129_rup_cert (124963576147 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082P06AtanUp = N3.frac (124963576147) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124963576147 : Int) * 1099511627776 = (124963576147 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G010082P06AtanRatio) = q11EdgeS002G010082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G010082P06AtanH0 : Rat := ((966717258503625288249767046260015376330614205490020583267347815321640341689464688213821565824124222562670385513667556973 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G010082P06AtanH1 : Rat := ((3187655203154792006320785992960391133713941063920864218595186980588759872795953553708283838348969 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G010082P06AtanH2 : Rat := ((2106319619582673135322029733391785793886945604602906820764385795407551693 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G010082P06AtanH3 : Rat := ((994794331144641584369500463541077893789542170855 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G010082P06AtanH4 : Rat := ((3289410239373036664962023 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G010082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082P06AtanP1 : Rat := ((3903973840799285053329 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G010082P06AtanP2 : Rat := ((15241011749645121478437698423195142373982241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G010082P06AtanP3 : Rat := ((59500511177929096424545915231680844150889714071537583159783930289 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G010082P06AtanP4 : Rat := ((232288439152820647066218605386813519874753593367814236067087482777535310809160583382081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G010082P06AtanP5 : Rat := ((906847989972708245834362605622497887950329355860414902861221800141995806968782829826063455791311363267997649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G010082P06AtanP6 : Rat := ((3540310830434865349716273152950745227349038644275679338018357002505557937008410362627661455565020722549296067762007352600011623521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G010082P06AtanH6_exact : hsum (-q11EdgeS002G010082P06AtanDown ^ 2) 6 0 = q11EdgeS002G010082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G010082P06AtanDown = N3.frac (62481788073) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62481788073 : Int) * (62481788073 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903973840799285053329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P06AtanDown ^ 2) = (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) := pow_two q11EdgeS002G010082P06AtanDown
  have hBridge8 : (q11EdgeS002G010082P06AtanDown ^ 2) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P06AtanDown ^ 2)) = N3.frac (-3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G010082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G010082P06AtanH5_exact : hsum (-q11EdgeS002G010082P06AtanDown ^ 2) 5 1 = q11EdgeS002G010082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G010082P06AtanDown = N3.frac (62481788073) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62481788073 : Int) * (62481788073 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903973840799285053329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P06AtanDown ^ 2) = (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) := pow_two q11EdgeS002G010082P06AtanDown
  have hBridge8 : (q11EdgeS002G010082P06AtanDown ^ 2) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P06AtanDown ^ 2)) = N3.frac (-3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3903973840799285053329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P06AtanDown ^ 2)) * q11EdgeS002G010082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082P06AtanDown ^ 2)) * q11EdgeS002G010082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082P06AtanDown ^ 2)) * q11EdgeS002G010082P06AtanH6)) = q11EdgeS002G010082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P06AtanDown ^ 2) 5 0 q11EdgeS002G010082P06AtanH6 q11EdgeS002G010082P06AtanH5 q11EdgeS002G010082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d2305b42db614fcc : q11EdgeS002G010082P06AtanH4 = N3.frac (3289410239373036664962023) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G010082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P06AtanH4_exact : hsum (-q11EdgeS002G010082P06AtanDown ^ 2) 4 2 = q11EdgeS002G010082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G010082P06AtanDown = N3.frac (62481788073) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62481788073 : Int) * (62481788073 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903973840799285053329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P06AtanDown ^ 2) = (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) := pow_two q11EdgeS002G010082P06AtanDown
  have hBridge8 : (q11EdgeS002G010082P06AtanDown ^ 2) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P06AtanDown ^ 2)) = N3.frac (-3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P06AtanH4 = N3.frac (3289410239373036664962023) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d2305b42db614fcc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3903973840799285053329 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3903973840799285053329 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P06AtanDown ^ 2)) * q11EdgeS002G010082P06AtanH5) = N3.frac (-3903973840799285053329) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3903973840799285053329 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3289410239373036664962023 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082P06AtanDown ^ 2)) * q11EdgeS002G010082P06AtanH5)) = N3.frac (3289410239373036664962023) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3289410239373036664962023 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3289410239373036664962023 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082P06AtanDown ^ 2)) * q11EdgeS002G010082P06AtanH5)) = q11EdgeS002G010082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P06AtanDown ^ 2) 4 1 q11EdgeS002G010082P06AtanH5 q11EdgeS002G010082P06AtanH4 q11EdgeS002G010082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0e8cb215a9b7952a : q11EdgeS002G010082P06AtanH3 = N3.frac (994794331144641584369500463541077893789542170855) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G010082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P06AtanH3_exact : hsum (-q11EdgeS002G010082P06AtanDown ^ 2) 3 3 = q11EdgeS002G010082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G010082P06AtanDown = N3.frac (62481788073) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62481788073 : Int) * (62481788073 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903973840799285053329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P06AtanDown ^ 2) = (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) := pow_two q11EdgeS002G010082P06AtanDown
  have hBridge8 : (q11EdgeS002G010082P06AtanDown ^ 2) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P06AtanDown ^ 2)) = N3.frac (-3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P06AtanH3 = N3.frac (994794331144641584369500463541077893789542170855) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0e8cb215a9b7952a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P06AtanH4 = N3.frac (3289410239373036664962023) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d2305b42db614fcc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3903973840799285053329 : Int) * (3289410239373036664962023 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1426863502907738842218979850195240317701636063 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P06AtanDown ^ 2)) * q11EdgeS002G010082P06AtanH4) = N3.frac (-1426863502907738842218979850195240317701636063) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1426863502907738842218979850195240317701636063 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (994794331144641584369500463541077893789542170855 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082P06AtanDown ^ 2)) * q11EdgeS002G010082P06AtanH4)) = N3.frac (994794331144641584369500463541077893789542170855) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (994794331144641584369500463541077893789542170855 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (994794331144641584369500463541077893789542170855 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082P06AtanDown ^ 2)) * q11EdgeS002G010082P06AtanH4)) = q11EdgeS002G010082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P06AtanDown ^ 2) 3 2 q11EdgeS002G010082P06AtanH4 q11EdgeS002G010082P06AtanH3 q11EdgeS002G010082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_441b4d64521c6f61 : q11EdgeS002G010082P06AtanH2 = N3.frac (2106319619582673135322029733391785793886945604602906820764385795407551693) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G010082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P06AtanH2_exact : hsum (-q11EdgeS002G010082P06AtanDown ^ 2) 2 4 = q11EdgeS002G010082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G010082P06AtanDown = N3.frac (62481788073) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62481788073 : Int) * (62481788073 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903973840799285053329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P06AtanDown ^ 2) = (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) := pow_two q11EdgeS002G010082P06AtanDown
  have hBridge8 : (q11EdgeS002G010082P06AtanDown ^ 2) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P06AtanDown ^ 2)) = N3.frac (-3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P06AtanH2 = N3.frac (2106319619582673135322029733391785793886945604602906820764385795407551693) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_441b4d64521c6f61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P06AtanH3 = N3.frac (994794331144641584369500463541077893789542170855) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0e8cb215a9b7952a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3903973840799285053329 : Int) * (994794331144641584369500463541077893789542170855 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3883651045764102241575014437907609093599191765114447645134333104526295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P06AtanDown ^ 2)) * q11EdgeS002G010082P06AtanH3) = N3.frac (-3883651045764102241575014437907609093599191765114447645134333104526295) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3883651045764102241575014437907609093599191765114447645134333104526295 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2106319619582673135322029733391785793886945604602906820764385795407551693 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082P06AtanDown ^ 2)) * q11EdgeS002G010082P06AtanH3)) = N3.frac (2106319619582673135322029733391785793886945604602906820764385795407551693) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2106319619582673135322029733391785793886945604602906820764385795407551693 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2106319619582673135322029733391785793886945604602906820764385795407551693 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082P06AtanDown ^ 2)) * q11EdgeS002G010082P06AtanH3)) = q11EdgeS002G010082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P06AtanDown ^ 2) 2 3 q11EdgeS002G010082P06AtanH3 q11EdgeS002G010082P06AtanH2 q11EdgeS002G010082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0734ec42aa4b1e30 : q11EdgeS002G010082P06AtanH1 = N3.frac (3187655203154792006320785992960391133713941063920864218595186980588759872795953553708283838348969) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G010082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P06AtanH1_exact : hsum (-q11EdgeS002G010082P06AtanDown ^ 2) 1 5 = q11EdgeS002G010082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G010082P06AtanDown = N3.frac (62481788073) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62481788073 : Int) * (62481788073 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903973840799285053329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P06AtanDown ^ 2) = (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) := pow_two q11EdgeS002G010082P06AtanDown
  have hBridge8 : (q11EdgeS002G010082P06AtanDown ^ 2) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P06AtanDown ^ 2)) = N3.frac (-3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P06AtanH1 = N3.frac (3187655203154792006320785992960391133713941063920864218595186980588759872795953553708283838348969) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0734ec42aa4b1e30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P06AtanH2 = N3.frac (2106319619582673135322029733391785793886945604602906820764385795407551693) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_441b4d64521c6f61
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3903973840799285053329 : Int) * (2106319619582673135322029733391785793886945604602906820764385795407551693 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-8223016695213057427034039944553950379260844718190203735993687475041753892945966158228829235997 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P06AtanDown ^ 2)) * q11EdgeS002G010082P06AtanH2) = N3.frac (-8223016695213057427034039944553950379260844718190203735993687475041753892945966158228829235997) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-8223016695213057427034039944553950379260844718190203735993687475041753892945966158228829235997 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3187655203154792006320785992960391133713941063920864218595186980588759872795953553708283838348969 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082P06AtanDown ^ 2)) * q11EdgeS002G010082P06AtanH2)) = N3.frac (3187655203154792006320785992960391133713941063920864218595186980588759872795953553708283838348969) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3187655203154792006320785992960391133713941063920864218595186980588759872795953553708283838348969 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3187655203154792006320785992960391133713941063920864218595186980588759872795953553708283838348969 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082P06AtanDown ^ 2)) * q11EdgeS002G010082P06AtanH2)) = q11EdgeS002G010082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P06AtanDown ^ 2) 1 4 q11EdgeS002G010082P06AtanH2 q11EdgeS002G010082P06AtanH1 q11EdgeS002G010082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1703dfc2fec0f108 : q11EdgeS002G010082P06AtanH0 = N3.frac (966717258503625288249767046260015376330614205490020583267347815321640341689464688213821565824124222562670385513667556973) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G010082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P06AtanH0_exact : hsum (-q11EdgeS002G010082P06AtanDown ^ 2) 0 6 = q11EdgeS002G010082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G010082P06AtanDown = N3.frac (62481788073) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62481788073 : Int) * (62481788073 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903973840799285053329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P06AtanDown ^ 2) = (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) := pow_two q11EdgeS002G010082P06AtanDown
  have hBridge8 : (q11EdgeS002G010082P06AtanDown ^ 2) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P06AtanDown ^ 2)) = N3.frac (-3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P06AtanH0 = N3.frac (966717258503625288249767046260015376330614205490020583267347815321640341689464688213821565824124222562670385513667556973) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1703dfc2fec0f108
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P06AtanH1 = N3.frac (3187655203154792006320785992960391133713941063920864218595186980588759872795953553708283838348969) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0734ec42aa4b1e30
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3903973840799285053329 : Int) * (3187655203154792006320785992960391133713941063920864218595186980588759872795953553708283838348969 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-4148174175534679540788501807523267826550570134248022630898134158974242760226581251425954696240098826804928167492389267 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P06AtanDown ^ 2)) * q11EdgeS002G010082P06AtanH1) = N3.frac (-4148174175534679540788501807523267826550570134248022630898134158974242760226581251425954696240098826804928167492389267) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-4148174175534679540788501807523267826550570134248022630898134158974242760226581251425954696240098826804928167492389267 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (966717258503625288249767046260015376330614205490020583267347815321640341689464688213821565824124222562670385513667556973 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082P06AtanDown ^ 2)) * q11EdgeS002G010082P06AtanH1)) = N3.frac (966717258503625288249767046260015376330614205490020583267347815321640341689464688213821565824124222562670385513667556973) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (966717258503625288249767046260015376330614205490020583267347815321640341689464688213821565824124222562670385513667556973 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (966717258503625288249767046260015376330614205490020583267347815321640341689464688213821565824124222562670385513667556973 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082P06AtanDown ^ 2)) * q11EdgeS002G010082P06AtanH1)) = q11EdgeS002G010082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P06AtanDown ^ 2) 0 5 q11EdgeS002G010082P06AtanH1 q11EdgeS002G010082P06AtanH0 q11EdgeS002G010082P06AtanH1_exact hBridge33
theorem q11EdgeS002G010082P06AtanP0_exact : (q11EdgeS002G010082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G010082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G010082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2e776e5f70b8bb69 : q11EdgeS002G010082P06AtanP1 = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G010082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P06AtanP1_exact : (q11EdgeS002G010082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G010082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G010082P06AtanP1 = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2e776e5f70b8bb69
  have hBridge2 : q11EdgeS002G010082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082P06AtanDown = N3.frac (62481788073) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62481788073 : Int) * (62481788073 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903973840799285053329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P06AtanDown ^ 2) = (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) := pow_two q11EdgeS002G010082P06AtanDown
  have hBridge10 : (q11EdgeS002G010082P06AtanDown ^ 2) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3903973840799285053329 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903973840799285053329 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P06AtanP0 * (q11EdgeS002G010082P06AtanDown ^ 2)) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3903973840799285053329 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3903973840799285053329 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P06AtanP0 * (q11EdgeS002G010082P06AtanDown ^ 2)) = q11EdgeS002G010082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P06AtanDown ^ 2) 0 q11EdgeS002G010082P06AtanP0 q11EdgeS002G010082P06AtanP1 q11EdgeS002G010082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b1b64d5bd9b6682e : q11EdgeS002G010082P06AtanP2 = N3.frac (15241011749645121478437698423195142373982241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G010082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P06AtanP2_exact : (q11EdgeS002G010082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G010082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G010082P06AtanP2 = N3.frac (15241011749645121478437698423195142373982241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b1b64d5bd9b6682e
  have hBridge2 : q11EdgeS002G010082P06AtanP1 = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2e776e5f70b8bb69
  have hBridge3 : q11EdgeS002G010082P06AtanDown = N3.frac (62481788073) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62481788073 : Int) * (62481788073 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903973840799285053329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P06AtanDown ^ 2) = (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) := pow_two q11EdgeS002G010082P06AtanDown
  have hBridge10 : (q11EdgeS002G010082P06AtanDown ^ 2) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3903973840799285053329 : Int) * (3903973840799285053329 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (15241011749645121478437698423195142373982241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P06AtanP1 * (q11EdgeS002G010082P06AtanDown ^ 2)) = N3.frac (15241011749645121478437698423195142373982241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15241011749645121478437698423195142373982241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (15241011749645121478437698423195142373982241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P06AtanP1 * (q11EdgeS002G010082P06AtanDown ^ 2)) = q11EdgeS002G010082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P06AtanDown ^ 2) 1 q11EdgeS002G010082P06AtanP1 q11EdgeS002G010082P06AtanP2 q11EdgeS002G010082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3c8a1d37f4979fce : q11EdgeS002G010082P06AtanP3 = N3.frac (59500511177929096424545915231680844150889714071537583159783930289) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G010082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P06AtanP3_exact : (q11EdgeS002G010082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G010082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G010082P06AtanP3 = N3.frac (59500511177929096424545915231680844150889714071537583159783930289) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3c8a1d37f4979fce
  have hBridge2 : q11EdgeS002G010082P06AtanP2 = N3.frac (15241011749645121478437698423195142373982241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b1b64d5bd9b6682e
  have hBridge3 : q11EdgeS002G010082P06AtanDown = N3.frac (62481788073) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62481788073 : Int) * (62481788073 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903973840799285053329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P06AtanDown ^ 2) = (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) := pow_two q11EdgeS002G010082P06AtanDown
  have hBridge10 : (q11EdgeS002G010082P06AtanDown ^ 2) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15241011749645121478437698423195142373982241 : Int) * (3903973840799285053329 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (59500511177929096424545915231680844150889714071537583159783930289 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P06AtanP2 * (q11EdgeS002G010082P06AtanDown ^ 2)) = N3.frac (59500511177929096424545915231680844150889714071537583159783930289) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59500511177929096424545915231680844150889714071537583159783930289 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (59500511177929096424545915231680844150889714071537583159783930289 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P06AtanP2 * (q11EdgeS002G010082P06AtanDown ^ 2)) = q11EdgeS002G010082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P06AtanDown ^ 2) 2 q11EdgeS002G010082P06AtanP2 q11EdgeS002G010082P06AtanP3 q11EdgeS002G010082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_17adc3a1acd2160a : q11EdgeS002G010082P06AtanP4 = N3.frac (232288439152820647066218605386813519874753593367814236067087482777535310809160583382081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G010082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P06AtanP4_exact : (q11EdgeS002G010082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G010082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G010082P06AtanP4 = N3.frac (232288439152820647066218605386813519874753593367814236067087482777535310809160583382081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_17adc3a1acd2160a
  have hBridge2 : q11EdgeS002G010082P06AtanP3 = N3.frac (59500511177929096424545915231680844150889714071537583159783930289) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3c8a1d37f4979fce
  have hBridge3 : q11EdgeS002G010082P06AtanDown = N3.frac (62481788073) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62481788073 : Int) * (62481788073 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903973840799285053329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P06AtanDown ^ 2) = (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) := pow_two q11EdgeS002G010082P06AtanDown
  have hBridge10 : (q11EdgeS002G010082P06AtanDown ^ 2) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59500511177929096424545915231680844150889714071537583159783930289 : Int) * (3903973840799285053329 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (232288439152820647066218605386813519874753593367814236067087482777535310809160583382081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P06AtanP3 * (q11EdgeS002G010082P06AtanDown ^ 2)) = N3.frac (232288439152820647066218605386813519874753593367814236067087482777535310809160583382081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (232288439152820647066218605386813519874753593367814236067087482777535310809160583382081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (232288439152820647066218605386813519874753593367814236067087482777535310809160583382081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P06AtanP3 * (q11EdgeS002G010082P06AtanDown ^ 2)) = q11EdgeS002G010082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P06AtanDown ^ 2) 3 q11EdgeS002G010082P06AtanP3 q11EdgeS002G010082P06AtanP4 q11EdgeS002G010082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d3b139b7a39ed1b2 : q11EdgeS002G010082P06AtanP5 = N3.frac (906847989972708245834362605622497887950329355860414902861221800141995806968782829826063455791311363267997649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G010082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P06AtanP5_exact : (q11EdgeS002G010082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G010082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G010082P06AtanP5 = N3.frac (906847989972708245834362605622497887950329355860414902861221800141995806968782829826063455791311363267997649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d3b139b7a39ed1b2
  have hBridge2 : q11EdgeS002G010082P06AtanP4 = N3.frac (232288439152820647066218605386813519874753593367814236067087482777535310809160583382081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_17adc3a1acd2160a
  have hBridge3 : q11EdgeS002G010082P06AtanDown = N3.frac (62481788073) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62481788073 : Int) * (62481788073 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903973840799285053329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P06AtanDown ^ 2) = (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) := pow_two q11EdgeS002G010082P06AtanDown
  have hBridge10 : (q11EdgeS002G010082P06AtanDown ^ 2) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (232288439152820647066218605386813519874753593367814236067087482777535310809160583382081 : Int) * (3903973840799285053329 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (906847989972708245834362605622497887950329355860414902861221800141995806968782829826063455791311363267997649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P06AtanP4 * (q11EdgeS002G010082P06AtanDown ^ 2)) = N3.frac (906847989972708245834362605622497887950329355860414902861221800141995806968782829826063455791311363267997649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (906847989972708245834362605622497887950329355860414902861221800141995806968782829826063455791311363267997649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (906847989972708245834362605622497887950329355860414902861221800141995806968782829826063455791311363267997649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P06AtanP4 * (q11EdgeS002G010082P06AtanDown ^ 2)) = q11EdgeS002G010082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P06AtanDown ^ 2) 4 q11EdgeS002G010082P06AtanP4 q11EdgeS002G010082P06AtanP5 q11EdgeS002G010082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_02dd73432cd5caf2 : q11EdgeS002G010082P06AtanP6 = N3.frac (3540310830434865349716273152950745227349038644275679338018357002505557937008410362627661455565020722549296067762007352600011623521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G010082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P06AtanP6_exact : (q11EdgeS002G010082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G010082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G010082P06AtanP6 = N3.frac (3540310830434865349716273152950745227349038644275679338018357002505557937008410362627661455565020722549296067762007352600011623521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_02dd73432cd5caf2
  have hBridge2 : q11EdgeS002G010082P06AtanP5 = N3.frac (906847989972708245834362605622497887950329355860414902861221800141995806968782829826063455791311363267997649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d3b139b7a39ed1b2
  have hBridge3 : q11EdgeS002G010082P06AtanDown = N3.frac (62481788073) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62481788073 : Int) * (62481788073 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903973840799285053329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P06AtanDown ^ 2) = (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanDown) := pow_two q11EdgeS002G010082P06AtanDown
  have hBridge10 : (q11EdgeS002G010082P06AtanDown ^ 2) = N3.frac (3903973840799285053329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (906847989972708245834362605622497887950329355860414902861221800141995806968782829826063455791311363267997649 : Int) * (3903973840799285053329 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3540310830434865349716273152950745227349038644275679338018357002505557937008410362627661455565020722549296067762007352600011623521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P06AtanP5 * (q11EdgeS002G010082P06AtanDown ^ 2)) = N3.frac (3540310830434865349716273152950745227349038644275679338018357002505557937008410362627661455565020722549296067762007352600011623521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3540310830434865349716273152950745227349038644275679338018357002505557937008410362627661455565020722549296067762007352600011623521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3540310830434865349716273152950745227349038644275679338018357002505557937008410362627661455565020722549296067762007352600011623521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P06AtanP5 * (q11EdgeS002G010082P06AtanDown ^ 2)) = q11EdgeS002G010082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P06AtanDown ^ 2) 5 q11EdgeS002G010082P06AtanP5 q11EdgeS002G010082P06AtanP6 q11EdgeS002G010082P06AtanP5_exact hBridge19
def q11EdgeS002G010082P06AtanSeries : QI := ⟨((237320872075485165220629923271966867941331166998291215400563480322910309385559666932217303870816856290310400994255611477137655556241913072928270253371595383 : Rat) / (5005 * 2 ^ 507)), ((237320872077562762502438045454168321635247024478418792922584582119769912656758442089493804295313356107866609778989317792966778749054270822052274526530135433 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G010082P06AtanShifted : QI := ⟨((237320872075485165220629923271966867941331166998291215400563480322910309385559666932217303870816856290310400994255611477137655556241913072928270253371595383 : Rat) / (5005 * 2 ^ 507)), ((237320872077562762502438045454168321635247024478418792922584582119769912656758442089493804295313356107866609778989317792966778749054270822052274526530135433 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G010082P06AtanPositive : QI := ⟨((58302708866821651899217939238188415379317497214268783691815482540264173599763641646774231326628866418058918527531831742834286980198687754149166440738796466417653183952219 : Rat) / (95462799072265625 * 2 ^ 507)), ((58302708866861278922767847818537658072874132245339602461774006282916012825625604042777230369161595630853380722822817661108495877205862401834803514052057882681775611693733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G010082P06AtanValue : QI := ⟨((1602679176425 : Rat) / 1099511627776), ((1602679176427 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1740fb891053cde9 : q11EdgeS002G010082P06AtanSeries.lo = N3.frac (237320872075485165220629923271966867941331166998291215400563480322910309385559666932217303870816856290310400994255611477137655556241913072928270253371595383) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db8308bbaee007bc : q11EdgeS002G010082P06AtanSeries.hi = N3.frac (237320872077562762502438045454168321635247024478418792922584582119769912656758442089493804295313356107866609778989317792966778749054270822052274526530135433) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P06AtanSeries_exact : atser q11EdgeS002G010082P06AtanRatio = q11EdgeS002G010082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G010082P06AtanRatio q11EdgeS002G010082P06AtanDown q11EdgeS002G010082P06AtanUp q11EdgeS002G010082P06AtanH0 q11EdgeS002G010082P06AtanP6 q11EdgeS002G010082P06AtanSeries
    q11EdgeS002G010082P06AtanDown_exact q11EdgeS002G010082P06AtanUp_exact q11EdgeS002G010082P06AtanH0_exact q11EdgeS002G010082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P06AtanDown = N3.frac (62481788073) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G010082P06AtanUp = N3.frac (124963576147) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G010082P06AtanH0 = N3.frac (966717258503625288249767046260015376330614205490020583267347815321640341689464688213821565824124222562670385513667556973) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1703dfc2fec0f108
  have hBridge7 : q11EdgeS002G010082P06AtanP6 = N3.frac (3540310830434865349716273152950745227349038644275679338018357002505557937008410362627661455565020722549296067762007352600011623521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_02dd73432cd5caf2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (62481788073 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62481788073 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G010082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (62481788073 : Int) * (966717258503625288249767046260015376330614205490020583267347815321640341689464688213821565824124222562670385513667556973 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (60402222872335072362625481676037467997610777169350739200118276097706274160168439425793019985259949264986655988618185539762639383029 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanH0) = N3.frac (60402222872335072362625481676037467997610777169350739200118276097706274160168439425793019985259949264986655988618185539762639383029) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (62481788073 : Int) * (3540310830434865349716273152950745227349038644275679338018357002505557937008410362627661455565020722549296067762007352600011623521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (221204951019777895211263209822047977902638836171920230986167914014207801024782579896318622474204331258178449201237990806221711798175784065033 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanP6) = N3.frac (221204951019777895211263209822047977902638836171920230986167914014207801024782579896318622474204331258178449201237990806221711798175784065033) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (221204951019777895211263209822047977902638836171920230986167914014207801024782579896318622474204331258178449201237990806221711798175784065033 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (221204951019777895211263209822047977902638836171920230986167914014207801024782579896318622474204331258178449201237990806221711798175784065033 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanP6) / (13 : Rat)) = N3.frac (221204951019777895211263209822047977902638836171920230986167914014207801024782579896318622474204331258178449201237990806221711798175784065033) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((60402222872335072362625481676037467997610777169350739200118276097706274160168439425793019985259949264986655988618185539762639383029 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (221204951019777895211263209822047977902638836171920230986167914014207801024782579896318622474204331258178449201237990806221711798175784065033 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (237320872075485165220629923271966867941331166998291215400563480322910309385559666932217303870816856290310400994255611477137655556241913072928270253371595383 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanH0) - ((q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanP6) / (13 : Rat))) = N3.frac (237320872075485165220629923271966867941331166998291215400563480322910309385559666932217303870816856290310400994255611477137655556241913072928270253371595383) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((60402222872335072362625481676037467997610777169350739200118276097706274160168439425793019985259949264986655988618185539762639383029 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (221204951019777895211263209822047977902638836171920230986167914014207801024782579896318622474204331258178449201237990806221711798175784065033 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (237320872075655493032915152251279540612894143941276247304415858900769658679350606939006386457337021629615538329324408883022608809162703791012865607101670793 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanH0) + ((q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanP6) / (13 : Rat))) = N3.frac (237320872075655493032915152251279540612894143941276247304415858900769658679350606939006386457337021629615538329324408883022608809162703791012865607101670793) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((124963576147 : Int) * 549755813888 - (62481788073 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G010082P06AtanUp - q11EdgeS002G010082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((237320872075655493032915152251279540612894143941276247304415858900769658679350606939006386457337021629615538329324408883022608809162703791012865607101670793 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (237320872077562762502438045454168321635247024478418792922584582119769912656758442089493804295313356107866609778989317792966778749054270822052274526530135433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanH0) + ((q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G010082P06AtanUp - q11EdgeS002G010082P06AtanDown)) = N3.frac (237320872077562762502438045454168321635247024478418792922584582119769912656758442089493804295313356107866609778989317792966778749054270822052274526530135433) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G010082P06AtanSeries.lo = N3.frac (237320872075485165220629923271966867941331166998291215400563480322910309385559666932217303870816856290310400994255611477137655556241913072928270253371595383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1740fb891053cde9
  have hBridge52 : q11EdgeS002G010082P06AtanSeries.hi = N3.frac (237320872077562762502438045454168321635247024478418792922584582119769912656758442089493804295313356107866609778989317792966778749054270822052274526530135433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db8308bbaee007bc
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (237320872075485165220629923271966867941331166998291215400563480322910309385559666932217303870816856290310400994255611477137655556241913072928270253371595383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (237320872075485165220629923271966867941331166998291215400563480322910309385559666932217303870816856290310400994255611477137655556241913072928270253371595383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanH0) - ((q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanP6) / (13 : Rat))) = q11EdgeS002G010082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (237320872077562762502438045454168321635247024478418792922584582119769912656758442089493804295313356107866609778989317792966778749054270822052274526530135433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (237320872077562762502438045454168321635247024478418792922584582119769912656758442089493804295313356107866609778989317792966778749054270822052274526530135433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanH0) + ((q11EdgeS002G010082P06AtanDown * q11EdgeS002G010082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G010082P06AtanUp - q11EdgeS002G010082P06AtanDown)) = q11EdgeS002G010082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_272f9ac4149a8961 : q11EdgeS002G010082P06AtanShifted.lo = N3.frac (237320872075485165220629923271966867941331166998291215400563480322910309385559666932217303870816856290310400994255611477137655556241913072928270253371595383) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_80d5939c8415c037 : q11EdgeS002G010082P06AtanShifted.hi = N3.frac (237320872077562762502438045454168321635247024478418792922584582119769912656758442089493804295313356107866609778989317792966778749054270822052274526530135433) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P06AtanShifted_exact : atanS q11EdgeS002G010082P06AtanReduced = q11EdgeS002G010082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G010082P06AtanReduced q11EdgeS002G010082P06AtanRatio q11EdgeS002G010082P06AtanIndex q11EdgeS002G010082P06AtanSeries q11EdgeS002G010082P06AtanShifted
    q11EdgeS002G010082P06AtanIndex_exact q11EdgeS002G010082P06AtanRatio_exact q11EdgeS002G010082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P06AtanSeries.lo = N3.frac (237320872075485165220629923271966867941331166998291215400563480322910309385559666932217303870816856290310400994255611477137655556241913072928270253371595383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1740fb891053cde9
  have hBridge5 : q11EdgeS002G010082P06AtanSeries.hi = N3.frac (237320872077562762502438045454168321635247024478418792922584582119769912656758442089493804295313356107866609778989317792966778749054270822052274526530135433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db8308bbaee007bc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (237320872075485165220629923271966867941331166998291215400563480322910309385559666932217303870816856290310400994255611477137655556241913072928270253371595383 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (237320872075485165220629923271966867941331166998291215400563480322910309385559666932217303870816856290310400994255611477137655556241913072928270253371595383 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G010082P06AtanSeries.lo) = N3.frac (237320872075485165220629923271966867941331166998291215400563480322910309385559666932217303870816856290310400994255611477137655556241913072928270253371595383) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (237320872077562762502438045454168321635247024478418792922584582119769912656758442089493804295313356107866609778989317792966778749054270822052274526530135433 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (237320872077562762502438045454168321635247024478418792922584582119769912656758442089493804295313356107866609778989317792966778749054270822052274526530135433 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G010082P06AtanSeries.hi) = N3.frac (237320872077562762502438045454168321635247024478418792922584582119769912656758442089493804295313356107866609778989317792966778749054270822052274526530135433) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G010082P06AtanShifted.lo = N3.frac (237320872075485165220629923271966867941331166998291215400563480322910309385559666932217303870816856290310400994255611477137655556241913072928270253371595383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_272f9ac4149a8961
  have hBridge17 : q11EdgeS002G010082P06AtanShifted.hi = N3.frac (237320872077562762502438045454168321635247024478418792922584582119769912656758442089493804295313356107866609778989317792966778749054270822052274526530135433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_80d5939c8415c037
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (237320872075485165220629923271966867941331166998291215400563480322910309385559666932217303870816856290310400994255611477137655556241913072928270253371595383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (237320872075485165220629923271966867941331166998291215400563480322910309385559666932217303870816856290310400994255611477137655556241913072928270253371595383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G010082P06AtanSeries.lo) = q11EdgeS002G010082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (237320872077562762502438045454168321635247024478418792922584582119769912656758442089493804295313356107866609778989317792966778749054270822052274526530135433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (237320872077562762502438045454168321635247024478418792922584582119769912656758442089493804295313356107866609778989317792966778749054270822052274526530135433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G010082P06AtanSeries.hi) = q11EdgeS002G010082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G010082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_77e856232b06cbfb : q11EdgeS002G010082P06AtanPositive.lo = N3.frac (58302708866821651899217939238188415379317497214268783691815482540264173599763641646774231326628866418058918527531831742834286980198687754149166440738796466417653183952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_217a7a25292bcc04 : q11EdgeS002G010082P06AtanPositive.hi = N3.frac (58302708866861278922767847818537658072874132245339602461774006282916012825625604042777230369161595630853380722822817661108495877205862401834803514052057882681775611693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P06AtanPositive_exact : atanP q11EdgeS002G010082P06AtanMagnitude = q11EdgeS002G010082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G010082P06AtanMagnitude q11EdgeS002G010082P06AtanReduced q11EdgeS002G010082P06AtanShifted q11EdgeS002G010082P06AtanPositive
    q11EdgeS002G010082P06AtanReduced_exact q11EdgeS002G010082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P06AtanMagnitude = N3.frac (3735574284645160507) (424561878000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (424561878000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424561877999999999 rfl
  have hInt7 : (1 : Int) * 424561878000000000 < (3735574284645160507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3311012406645160506 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G010082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G010082P06AtanShifted.lo = N3.frac (237320872075485165220629923271966867941331166998291215400563480322910309385559666932217303870816856290310400994255611477137655556241913072928270253371595383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_272f9ac4149a8961
  have hBridge24 : q11EdgeS002G010082P06AtanShifted.hi = N3.frac (237320872077562762502438045454168321635247024478418792922584582119769912656758442089493804295313356107866609778989317792966778749054270822052274526530135433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_80d5939c8415c037
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (237320872077562762502438045454168321635247024478418792922584582119769912656758442089493804295313356107866609778989317792966778749054270822052274526530135433 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58302708866821651899217939238188415379317497214268783691815482540264173599763641646774231326628866418058918527531831742834286980198687754149166440738796466417653183952219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082P06AtanShifted.hi) = N3.frac (58302708866821651899217939238188415379317497214268783691815482540264173599763641646774231326628866418058918527531831742834286980198687754149166440738796466417653183952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (237320872075485165220629923271966867941331166998291215400563480322910309385559666932217303870816856290310400994255611477137655556241913072928270253371595383 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58302708866861278922767847818537658072874132245339602461774006282916012825625604042777230369161595630853380722822817661108495877205862401834803514052057882681775611693733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082P06AtanShifted.lo) = N3.frac (58302708866861278922767847818537658072874132245339602461774006282916012825625604042777230369161595630853380722822817661108495877205862401834803514052057882681775611693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G010082P06AtanPositive.lo = N3.frac (58302708866821651899217939238188415379317497214268783691815482540264173599763641646774231326628866418058918527531831742834286980198687754149166440738796466417653183952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_77e856232b06cbfb
  have hBridge46 : q11EdgeS002G010082P06AtanPositive.hi = N3.frac (58302708866861278922767847818537658072874132245339602461774006282916012825625604042777230369161595630853380722822817661108495877205862401834803514052057882681775611693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_217a7a25292bcc04
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (58302708866821651899217939238188415379317497214268783691815482540264173599763641646774231326628866418058918527531831742834286980198687754149166440738796466417653183952219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58302708866821651899217939238188415379317497214268783691815482540264173599763641646774231326628866418058918527531831742834286980198687754149166440738796466417653183952219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082P06AtanShifted.hi) = q11EdgeS002G010082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (58302708866861278922767847818537658072874132245339602461774006282916012825625604042777230369161595630853380722822817661108495877205862401834803514052057882681775611693733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58302708866861278922767847818537658072874132245339602461774006282916012825625604042777230369161595630853380722822817661108495877205862401834803514052057882681775611693733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082P06AtanShifted.lo) = q11EdgeS002G010082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G010082P06AtanValue_exact : atanI q11EdgeS002G010082P06AtanArgument = q11EdgeS002G010082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G010082P06AtanArgument q11EdgeS002G010082P06AtanMagnitude q11EdgeS002G010082P06AtanPositive q11EdgeS002G010082P06AtanValue
    q11EdgeS002G010082P06AtanMagnitude_exact q11EdgeS002G010082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P06AtanArgument = N3.frac (3735574284645160507) (424561878000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (424561878000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424561877999999999 rfl
  have hInt7 : (0 : Int) * 424561878000000000 ≤ (3735574284645160507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3735574284645160507 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G010082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082P06AtanPositive.lo = N3.frac (58302708866821651899217939238188415379317497214268783691815482540264173599763641646774231326628866418058918527531831742834286980198687754149166440738796466417653183952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_77e856232b06cbfb
  have hBridge10 : q11EdgeS002G010082P06AtanPositive.hi = N3.frac (58302708866861278922767847818537658072874132245339602461774006282916012825625604042777230369161595630853380722822817661108495877205862401834803514052057882681775611693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_217a7a25292bcc04
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1602679176425 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (58302708866821651899217939238188415379317497214268783691815482540264173599763641646774231326628866418058918527531831742834286980198687754149166440738796466417653183952219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27722399187111624404079943250284407272261258583287836268193581670276944942983841239274542047488873527647992976283787455756486654294523658048114335790771749133473697234944 rfl
  have hInt13 : (58302708866821651899217939238188415379317497214268783691815482540264173599763641646774231326628866418058918527531831742834286980198687754149166440738796466417653183952219 : Int) * 1099511627776 < ((1602679176425 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12275940638377120858166185735609473970034379699049906093534624622011018072166051698202915989843036400428637526788571322078309168489061283924320431262028250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G010082P06AtanPositive.lo) = N3.frac (1602679176425) 1099511627776 := root129_rdn_cert (1602679176425 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1602679176427 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (58302708866861278922767847818537658072874132245339602461774006282916012825625604042777230369161595630853380722822817661108495877205862401834803514052057882681775611693733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31294432528900748297618934825721055887785902391140622195532841445722972638792541734727638525623177662457691454780957744941822459065068330312388932718343023354471207927807 rfl
  have hInt17 : (58302708866861278922767847818537658072874132245339602461774006282916012825625604042777230369161595630853380722822817661108495877205862401834803514052057882681775611693733 : Int) * 1099511627776 ≤ (1602679176427 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8703907296587996964627194160172825354509735891197120166195364846564990376357351202749819511708732265618939048291401032892973363718516611660045834334456976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G010082P06AtanPositive.hi) = N3.frac (1602679176427) 1099511627776 := root129_rup_cert (1602679176427 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G010082P06AtanValue.lo = N3.frac (1602679176425) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G010082P06AtanValue.hi = N3.frac (1602679176427) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1602679176425 : Int) * 1099511627776 = (1602679176425 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G010082P06AtanPositive.lo) = q11EdgeS002G010082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1602679176427 : Int) * 1099511627776 = (1602679176427 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G010082P06AtanPositive.hi) = q11EdgeS002G010082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G010082P06 : EV := ⟨⟨((-759774714539 : Rat) / 1099511627776), ((-94971839317 : Rat) / 137438953472)⟩, ⟨((23273056789 : Rat) / 68719476736), ((372368908625 : Rat) / 1099511627776)⟩, ⟨((1602679176425 : Rat) / 1099511627776), ((1602679176427 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G010082P06AtU_exact : edge q11EdgeS002G010082P06U q11EdgeS002G010082Y = q11EdgeS002G010082P06 := by
  refine q11Edge082_exact q11EdgeS002G010082P06U q11EdgeS002G010082Y q11EdgeS002G010082P06LogArgument q11EdgeS002G010082P06AtanArgument q11EdgeS002G010082P06LogValue q11EdgeS002G010082P06AtanValue q11EdgeS002G010082P06
    q11EdgeS002G010082P06LogArgument_exact q11EdgeS002G010082P06AtanArgument_exact q11EdgeS002G010082P06LogValue_exact q11EdgeS002G010082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P06U = N3.frac (11206722853935481521) (8038669054133645000) := rfl
  have hBridge5 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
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
  have hInt17 : 0 < (8038669054133645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8038669054133644999 rfl
  have hInt18 : (0 : Int) * 8038669054133645000 ≤ (11206722853935481521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11206722853935481521 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G010082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1607733810826729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1607733810826728 rfl
  have hInt22 : (0 : Int) * 1607733810826729 ≤ (254737126800000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254737126800000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G010082P06LogValue.lo = N3.frac (23273056789) (34359738368) := rfl
  have hBridge25 : q11EdgeS002G010082P06LogValue.hi = N3.frac (372368908625) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (23273056789 : Int) * (68719476736 : Int) = (23273056789 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P06LogValue.lo) = N3.frac (23273056789) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (372368908625 : Int) * (1099511627776 : Int) = (372368908625 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P06LogValue.hi) = N3.frac (372368908625) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G010082P06AtanValue.lo = N3.frac (1602679176425) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G010082P06AtanValue.hi = N3.frac (1602679176427) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((23273056789 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-45446419947 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P06LogValue.lo) - (1 : Rat)) = N3.frac (-45446419947) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (552413131053940142212382720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11206722853935481521 : Int) * (-45446419947 : Int) * (552413131053940142212382720000 : Int) = (-509305433049594234847024299387 : Int) * 8038669054133645000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS002G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P06LogValue.lo) - (1 : Rat))) = N3.frac (-509305433049594234847024299387) (552413131053940142212382720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (254737126800000 : Int) * (1602679176425 : Int) * (13810328276348503555309568 : Int) = (3189546004567928091328125 : Int) * 1607733810826729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G010082Y * q11EdgeS002G010082P06AtanValue.lo) = N3.frac (3189546004567928091328125) (13810328276348503555309568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (552413131053940142212382720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (552413131053940142212382720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-509305433049594234847024299387 : Int) * 13810328276348503555309568 + (3189546004567928091328125 : Int) * 552413131053940142212382720000) * (552413131053940142212382720000 : Int) = (-381723592866877111193899299387 : Int) * 552413131053940142212382720000 * 13810328276348503555309568 := rfl
  have hBridge57 : ((q11EdgeS002G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P06AtanValue.lo)) = N3.frac (-381723592866877111193899299387) (552413131053940142212382720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((372368908625 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-727142719151 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P06LogValue.hi) - (1 : Rat)) = N3.frac (-727142719151) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8838610096863042275398123520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11206722853935481521 : Int) * (-727142719151 : Int) * (8838610096863042275398123520000 : Int) = (-8148886928782301034698453308671 : Int) * 8038669054133645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P06LogValue.hi) - (1 : Rat))) = N3.frac (-8148886928782301034698453308671) (8838610096863042275398123520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (254737126800000 : Int) * (1602679176427 : Int) * (13810328276348503555309568 : Int) = (3189546004571908358934375 : Int) * 1607733810826729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G010082Y * q11EdgeS002G010082P06AtanValue.hi) = N3.frac (3189546004571908358934375) (13810328276348503555309568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8838610096863042275398123520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8838610096863042275398123520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8148886928782301034698453308671 : Int) * 13810328276348503555309568 + (3189546004571908358934375 : Int) * 8838610096863042275398123520000) * (8838610096863042275398123520000 : Int) = (-6107577485856279684980453308671 : Int) * 8838610096863042275398123520000 * 13810328276348503555309568 := rfl
  have hBridge77 : ((q11EdgeS002G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P06AtanValue.hi)) = N3.frac (-6107577485856279684980453308671) (8838610096863042275398123520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (552413131053940142212382720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-759774714539 : Int) * 552413131053940142212382720000 ≤ (-381723592866877111193899299387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 539412758045375569390037106688 rfl
  have hInt80 : (-381723592866877111193899299387 : Int) * 1099511627776 < ((-759774714539 : Int)+1) * 552413131053940142212382720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13000373008564572822345613311 rfl
  have hBridge81 : (rdn ((q11EdgeS002G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P06AtanValue.lo))) = N3.frac (-759774714539) 1099511627776 := root129_rdn_cert (-759774714539 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8838610096863042275398123520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-759774714536 : Int)-1) * 8838610096863042275398123520000 < (-6107577485856279684980453308671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6076170351593519274249424994303 rfl
  have hInt84 : (-6107577485856279684980453308671 : Int) * 1099511627776 ≤ (-759774714536 : Int) * 8838610096863042275398123520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2762439745269523001148698525696 rfl
  have hBridge85 : (rup ((q11EdgeS002G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P06AtanValue.hi))) = N3.frac (-759774714536) 1099511627776 := root129_rup_cert (-759774714536 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G010082P06.g.lo = N3.frac (-759774714539) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-759774714539 : Int) * 1099511627776 = (-759774714539 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P06AtanValue.lo))) = q11EdgeS002G010082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G010082P06.g.hi = N3.frac (-94971839317) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-759774714536 : Int) * 137438953472 = (-94971839317 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P06AtanValue.hi))) = q11EdgeS002G010082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G010082P06.l.lo = N3.frac (23273056789) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (23273056789 : Int) * 68719476736 = (23273056789 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P06LogValue.lo) = q11EdgeS002G010082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G010082P06.l.hi = N3.frac (372368908625) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (372368908625 : Int) * 1099511627776 = (372368908625 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P06LogValue.hi) = q11EdgeS002G010082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G010082P06.a.lo = N3.frac (1602679176425) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1602679176425 : Int) * 1099511627776 = (1602679176425 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G010082P06AtanValue.lo = q11EdgeS002G010082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G010082P06.a.hi = N3.frac (1602679176427) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1602679176427 : Int) * 1099511627776 = (1602679176427 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G010082P06AtanValue.hi = q11EdgeS002G010082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G010082P06_exact : edge (q11EdgeS002G010082X - pinnedEdge 6) q11EdgeS002G010082Y = q11EdgeS002G010082P06 := by
  rw [q11EdgeS002G010082P06U_exact]
  exact q11EdgeS002G010082P06AtU_exact

end Li2Lean.P0.Q11Data
end
