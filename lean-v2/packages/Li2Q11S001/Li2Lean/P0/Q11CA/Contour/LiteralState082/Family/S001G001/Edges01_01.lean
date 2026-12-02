/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G001.Coordinates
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
def q11EdgeS001G001082P01U : Rat := ((203086753120724678567 : Rat) / 100101384004713102500)
def q11EdgeS001G001082P01LogArgument : Rat := ((41297396079029773050880893917105469173489 : Rat) / 10020287079659032166389933335175506250000)
def q11EdgeS001G001082P01AtanArgument : Rat := ((203086753120724678567 : Rat) / 7291555795000000000)
theorem q11EdgeS001G001082P01U_exact : q11EdgeS001G001082X - pinnedEdge 1 = q11EdgeS001G001082P01U := by
  have hBridge1 : q11EdgeS001G001082X = N3.frac (481249544244984184009) (200202768009426205000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100101384004713102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481249544244984184009 : Int) * 32 - (12 : Int) * 200202768009426205000) * (100101384004713102500 : Int) = (203086753120724678567 : Int) * 200202768009426205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G001082X - pinnedEdge 1) = N3.frac (203086753120724678567) (100101384004713102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G001082P01U = N3.frac (203086753120724678567) (100101384004713102500) := rfl
  have hInt9 : (100101384004713102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100101384004713102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (203086753120724678567 : Int) * 100101384004713102500 = (203086753120724678567 : Int) * 100101384004713102500 := rfl
  have hBridge12 : (q11EdgeS001G001082X - pinnedEdge 1) = q11EdgeS001G001082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G001082P01LogArgument_exact : q11EdgeS001G001082P01U ^ 2 + q11EdgeS001G001082Y ^ 2 = q11EdgeS001G001082P01LogArgument := by
  have hBridge1 : q11EdgeS001G001082P01U = N3.frac (203086753120724678567) (100101384004713102500) := rfl
  have hInt2 : (100101384004713102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (100101384004713102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (203086753120724678567 : Int) * (203086753120724678567 : Int) * (10020287079659032166389933335175506250000 : Int) = (41244229293118174968855893917105469173489 : Int) * 100101384004713102500 * 100101384004713102500 := rfl
  have hBridge6 : (q11EdgeS001G001082P01U * q11EdgeS001G001082P01U) = N3.frac (41244229293118174968855893917105469173489) (10020287079659032166389933335175506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P01U ^ 2) = (q11EdgeS001G001082P01U * q11EdgeS001G001082P01U) := pow_two q11EdgeS001G001082P01U
  have hBridge8 : (q11EdgeS001G001082P01U ^ 2) = N3.frac (41244229293118174968855893917105469173489) (10020287079659032166389933335175506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt10 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1603245932745445146622389333628081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2916622318000000 : Int) * (2916622318000000 : Int) * (1603245932745445146622389333628081 : Int) = (8506685745855693124000000000000 : Int) * 40040553601885241 * 40040553601885241 := rfl
  have hBridge14 : (q11EdgeS001G001082Y * q11EdgeS001G001082Y) = N3.frac (8506685745855693124000000000000) (1603245932745445146622389333628081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G001082Y ^ 2) = (q11EdgeS001G001082Y * q11EdgeS001G001082Y) := pow_two q11EdgeS001G001082Y
  have hBridge16 : (q11EdgeS001G001082Y ^ 2) = N3.frac (8506685745855693124000000000000) (1603245932745445146622389333628081) := hBridge15.trans hBridge14
  have hInt17 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1603245932745445146622389333628081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((41244229293118174968855893917105469173489 : Int) * 1603245932745445146622389333628081 + (8506685745855693124000000000000 : Int) * 10020287079659032166389933335175506250000) * (10020287079659032166389933335175506250000 : Int) = (41297396079029773050880893917105469173489 : Int) * 10020287079659032166389933335175506250000 * 1603245932745445146622389333628081 := rfl
  have hBridge21 : ((q11EdgeS001G001082P01U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = N3.frac (41297396079029773050880893917105469173489) (10020287079659032166389933335175506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G001082P01LogArgument = N3.frac (41297396079029773050880893917105469173489) (10020287079659032166389933335175506250000) := rfl
  have hInt23 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41297396079029773050880893917105469173489 : Int) * 10020287079659032166389933335175506250000 = (41297396079029773050880893917105469173489 : Int) * 10020287079659032166389933335175506250000 := rfl
  have hBridge26 : ((q11EdgeS001G001082P01U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = q11EdgeS001G001082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G001082P01AtanArgument_exact : q11EdgeS001G001082P01U / q11EdgeS001G001082Y = q11EdgeS001G001082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G001082P01U = N3.frac (203086753120724678567) (100101384004713102500) := rfl
  have hBridge2 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt3 : (100101384004713102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7291555795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2916622318000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (203086753120724678567 : Int) * 40040553601885241 * (7291555795000000000 : Int) = (203086753120724678567 : Int) * 100101384004713102500 * (2916622318000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G001082P01U / q11EdgeS001G001082Y) = N3.frac (203086753120724678567) (7291555795000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G001082P01AtanArgument = N3.frac (203086753120724678567) (7291555795000000000) := rfl
  have hInt10 : (7291555795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7291555795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203086753120724678567 : Int) * 7291555795000000000 = (203086753120724678567 : Int) * 7291555795000000000 := rfl
  have hBridge13 : (q11EdgeS001G001082P01U / q11EdgeS001G001082Y) = q11EdgeS001G001082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G001082P01LogK : Int := 2
def q11EdgeS001G001082P01LogDown : Rat := ((566437952635 : Rat) / 549755813888)
def q11EdgeS001G001082P01LogUp : Rat := ((1132875905271 : Rat) / 1099511627776)
def q11EdgeS001G001082P01LogY : Rat := ((16682138747 : Rat) / 1116193766523)
theorem q11EdgeS001G001082P01LogK_exact : logRed q11EdgeS001G001082P01LogArgument = q11EdgeS001G001082P01LogK := by
  have hBridge1 : q11EdgeS001G001082P01LogArgument = N3.frac (41297396079029773050880893917105469173489) (10020287079659032166389933335175506250000) := rfl
  have hInt2 : (10020287079659032166389933335175506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-852778617864284941138523474815550662591 : Int) * 41297396079029773050880893917105469173489 + (3514623490294983011697659705143562207613 : Int) * 10020287079659032166389933335175506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G001082P01LogArgument.num = (41297396079029773050880893917105469173489 : Int) ∧ q11EdgeS001G001082P01LogArgument.den = (10020287079659032166389933335175506250000 : Nat) := N3.canonical hInt2 (-852778617864284941138523474815550662591) (3514623490294983011697659705143562207613) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 41297396079029773050880893917105469173489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (41297396079029773050880893917105469173489 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 41297396079029773050880893917105469173489 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10020287079659032166389933335175506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10020287079659032166389933335175506250000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10020287079659032166389933335175506250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41297396079029773050880893917105469173489 : Int) * 1 * (40081148318636128665559733340702025000000 : Int) = (41297396079029773050880893917105469173489 : Int) * 10020287079659032166389933335175506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G001082P01LogArgument / pow2z (2 : Int)) = N3.frac (41297396079029773050880893917105469173489) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40081148318636128665559733340702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40081148318636128665559733340702024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (41297396079029773050880893917105469173489 : Int) * 3 ≤ (4 : Int) * 40081148318636128665559733340702025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36432405037455195509596251611491692479533 rfl
  have hBridge42 : (q11EdgeS001G001082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (40081148318636128665559733340702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40081148318636128665559733340702024999999 rfl
  have hInt45 : (2 : Int) * 40081148318636128665559733340702025000000 ≤ (41297396079029773050880893917105469173489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43729891599817061821523215069912357520467 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G001082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G001082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G001082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 41297396079029773050880893917105469173489 : Int) - (Nat.log2 10020287079659032166389933335175506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G001082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G001082P01LogDown_exact : rdn (q11EdgeS001G001082P01LogArgument / pow2z q11EdgeS001G001082P01LogK) = q11EdgeS001G001082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G001082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G001082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P01LogArgument = N3.frac (41297396079029773050880893917105469173489) (10020287079659032166389933335175506250000) := rfl
  have hInt10 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41297396079029773050880893917105469173489 : Int) * 1 * (40081148318636128665559733340702025000000 : Int) = (41297396079029773050880893917105469173489 : Int) * 10020287079659032166389933335175506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P01LogArgument / pow2z q11EdgeS001G001082P01LogK) = N3.frac (41297396079029773050880893917105469173489) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40081148318636128665559733340702025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1132875905270 : Int) * 40081148318636128665559733340702025000000 ≤ (41297396079029773050880893917105469173489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28183032217729361887003312017907985230464 rfl
  have hInt18 : (41297396079029773050880893917105469173489 : Int) * 1099511627776 < ((1132875905270 : Int)+1) * 40081148318636128665559733340702025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11898116100906766778556421322794039769535 rfl
  have hBridge19 : (rdn (q11EdgeS001G001082P01LogArgument / pow2z q11EdgeS001G001082P01LogK)) = N3.frac (1132875905270) 1099511627776 := root129_rdn_cert (1132875905270 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082P01LogDown = N3.frac (566437952635) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132875905270 : Int) * 549755813888 = (566437952635 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G001082P01LogArgument / pow2z q11EdgeS001G001082P01LogK)) = q11EdgeS001G001082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082P01LogUp_exact : rup (q11EdgeS001G001082P01LogArgument / pow2z q11EdgeS001G001082P01LogK) = q11EdgeS001G001082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G001082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G001082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P01LogArgument = N3.frac (41297396079029773050880893917105469173489) (10020287079659032166389933335175506250000) := rfl
  have hInt10 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41297396079029773050880893917105469173489 : Int) * 1 * (40081148318636128665559733340702025000000 : Int) = (41297396079029773050880893917105469173489 : Int) * 10020287079659032166389933335175506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P01LogArgument / pow2z q11EdgeS001G001082P01LogK) = N3.frac (41297396079029773050880893917105469173489) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40081148318636128665559733340702025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1132875905271 : Int)-1) * 40081148318636128665559733340702025000000 < (41297396079029773050880893917105469173489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28183032217729361887003312017907985230463 rfl
  have hInt18 : (41297396079029773050880893917105469173489 : Int) * 1099511627776 ≤ (1132875905271 : Int) * 40081148318636128665559733340702025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11898116100906766778556421322794039769536 rfl
  have hBridge19 : (rup (q11EdgeS001G001082P01LogArgument / pow2z q11EdgeS001G001082P01LogK)) = N3.frac (1132875905271) 1099511627776 := root129_rup_cert (1132875905271 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082P01LogUp = N3.frac (1132875905271) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132875905271 : Int) * 1099511627776 = (1132875905271 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G001082P01LogArgument / pow2z q11EdgeS001G001082P01LogK)) = q11EdgeS001G001082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082P01LogY_exact : logCoordinate q11EdgeS001G001082P01LogDown = q11EdgeS001G001082P01LogY := by
  have hBridge1 : q11EdgeS001G001082P01LogDown = N3.frac (566437952635) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((566437952635 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (16682138747 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G001082P01LogDown - (1 : Rat)) = N3.frac (16682138747) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((566437952635 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1116193766523 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G001082P01LogDown + (1 : Rat)) = N3.frac (1116193766523) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16682138747 : Int) * 549755813888 * (1116193766523 : Int) = (16682138747 : Int) * 549755813888 * (1116193766523 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G001082P01LogDown - (1 : Rat)) / (q11EdgeS001G001082P01LogDown + (1 : Rat))) = N3.frac (16682138747) (1116193766523) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G001082P01LogDown = ((q11EdgeS001G001082P01LogDown - (1 : Rat)) / (q11EdgeS001G001082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G001082P01LogDown = N3.frac (16682138747) (1116193766523) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G001082P01LogY = N3.frac (16682138747) (1116193766523) := rfl
  have hInt23 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16682138747 : Int) * 1116193766523 = (16682138747 : Int) * 1116193766523 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G001082P01LogDown = q11EdgeS001G001082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G001082P01LogH0 : Rat := ((128424087212314127812556653666333091589151672127064407073614937088465331109346904897896822326208979955690852984010002689612 : Rat) / 128414524625823615879666025246609181283748220012743446805693512278747685443571143467501198888610222015700661862938533119985)
def q11EdgeS001G001082P01LogH1 : Rat := ((34361484515707330254549093936887949146533904050168699790349830597726549488996561032967594531264403 : Rat) / 103070637627960895365327052207117137879058925375081286735106048095028747842268483274062560254541465)
def q11EdgeS001G001082P01LogH2 : Rat := ((16548364217682447741464683886259760200605767939459143007298692660457317472 : Rat) / 82728619460995740787941076055830207861485434484604726123147646139348723585)
def q11EdgeS001G001082P01LogH3 : Rat := ((1897509702021406479109614962180020371574605893839 : Rat) / 13280260286399166257980285127422648500289381637973)
def q11EdgeS001G001082P01LogH4 : Rat := ((169225659412980039742900 : Rat) / 1522752640963646198956091)
def q11EdgeS001G001082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082P01LogP1 : Rat := ((278293753174158730009 : Rat) / 1245888524424801435509529)
def q11EdgeS001G001082P01LogP2 : Rat := ((77447413055759582214167930792347757140081 : Rat) / 1552238215293409043140552807101348526007849801841)
def q11EdgeS001G001082P01LogP3 : Rat := ((21553131252916675500366377973698632089096378692989068871390729 : Rat) / 1933915779607692641796025154551874988969789377562188402878776143517242889)
def q11EdgeS001G001082P01LogP4 : Rat := ((5998101789029439788005367383559300617143486174318722613766703849576781316256686561 : Rat) / 2409443477017267683864788233413127898471507346430471637963518007416256443066016492120942966989281)
def q11EdgeS001G001082P01LogP5 : Rat := ((1669234258789638816133616155506257241596235888576729019797304201943028096413656820578537350318137709049 : Rat) / 3001897978266006604979205784985669172866841506791405250003224962360335503875689068071456597396083112055340147445316358649)
def q11EdgeS001G001082P01LogP6 : Rat := ((464537466805453542254618931082908792042899009754567677692713842280629099547639440496056069866229128596247066422946587151441 : Rat) / 3740030242615629618872346238630601568986033476925340226796589025576895601335863253476822753344711652139408920613590694840584627246734460221066321)
theorem q11EdgeS001G001082P01LogH6_exact : hsum (q11EdgeS001G001082P01LogY ^ 2) 6 0 = q11EdgeS001G001082P01LogH6 := by
  have hBridge1 : q11EdgeS001G001082P01LogY = N3.frac (16682138747) (1116193766523) := rfl
  have hInt2 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16682138747 : Int) * (16682138747 : Int) * (1245888524424801435509529 : Int) = (278293753174158730009 : Int) * 1116193766523 * 1116193766523 := rfl
  have hBridge6 : (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) = N3.frac (278293753174158730009) (1245888524424801435509529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P01LogY ^ 2) = (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) := pow_two q11EdgeS001G001082P01LogY
  have hBridge8 : (q11EdgeS001G001082P01LogY ^ 2) = N3.frac (278293753174158730009) (1245888524424801435509529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G001082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G001082P01LogH5_exact : hsum (q11EdgeS001G001082P01LogY ^ 2) 5 1 = q11EdgeS001G001082P01LogH5 := by
  have hBridge1 : q11EdgeS001G001082P01LogY = N3.frac (16682138747) (1116193766523) := rfl
  have hInt2 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16682138747 : Int) * (16682138747 : Int) * (1245888524424801435509529 : Int) = (278293753174158730009 : Int) * 1116193766523 * 1116193766523 := rfl
  have hBridge6 : (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) = N3.frac (278293753174158730009) (1245888524424801435509529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P01LogY ^ 2) = (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) := pow_two q11EdgeS001G001082P01LogY
  have hBridge8 : (q11EdgeS001G001082P01LogY ^ 2) = N3.frac (278293753174158730009) (1245888524424801435509529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (278293753174158730009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1245888524424801435509529 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G001082P01LogY ^ 2) * q11EdgeS001G001082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082P01LogY ^ 2) * q11EdgeS001G001082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082P01LogY ^ 2) * q11EdgeS001G001082P01LogH6)) = q11EdgeS001G001082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P01LogY ^ 2) 5 0 q11EdgeS001G001082P01LogH6 q11EdgeS001G001082P01LogH5 q11EdgeS001G001082P01LogH6_exact hBridge32
theorem q11EdgeS001G001082P01LogH4_exact : hsum (q11EdgeS001G001082P01LogY ^ 2) 4 2 = q11EdgeS001G001082P01LogH4 := by
  have hBridge1 : q11EdgeS001G001082P01LogY = N3.frac (16682138747) (1116193766523) := rfl
  have hInt2 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16682138747 : Int) * (16682138747 : Int) * (1245888524424801435509529 : Int) = (278293753174158730009 : Int) * 1116193766523 * 1116193766523 := rfl
  have hBridge6 : (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) = N3.frac (278293753174158730009) (1245888524424801435509529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P01LogY ^ 2) = (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) := pow_two q11EdgeS001G001082P01LogY
  have hBridge8 : (q11EdgeS001G001082P01LogY ^ 2) = N3.frac (278293753174158730009) (1245888524424801435509529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P01LogH4 = N3.frac (169225659412980039742900) (1522752640963646198956091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13704773768672815790604819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (278293753174158730009 : Int) * (1 : Int) * (13704773768672815790604819 : Int) = (278293753174158730009 : Int) * 1245888524424801435509529 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G001082P01LogY ^ 2) * q11EdgeS001G001082P01LogH5) = N3.frac (278293753174158730009) (13704773768672815790604819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13704773768672815790604819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1522752640963646198956091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13704773768672815790604819 + (278293753174158730009 : Int) * 9) * (1522752640963646198956091 : Int) = (169225659412980039742900 : Int) * 9 * 13704773768672815790604819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082P01LogY ^ 2) * q11EdgeS001G001082P01LogH5)) = N3.frac (169225659412980039742900) (1522752640963646198956091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1522752640963646198956091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1522752640963646198956091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (169225659412980039742900 : Int) * 1522752640963646198956091 = (169225659412980039742900 : Int) * 1522752640963646198956091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082P01LogY ^ 2) * q11EdgeS001G001082P01LogH5)) = q11EdgeS001G001082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P01LogY ^ 2) 4 1 q11EdgeS001G001082P01LogH5 q11EdgeS001G001082P01LogH4 q11EdgeS001G001082P01LogH5_exact hBridge32
theorem q11EdgeS001G001082P01LogH3_exact : hsum (q11EdgeS001G001082P01LogY ^ 2) 3 3 = q11EdgeS001G001082P01LogH3 := by
  have hBridge1 : q11EdgeS001G001082P01LogY = N3.frac (16682138747) (1116193766523) := rfl
  have hInt2 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16682138747 : Int) * (16682138747 : Int) * (1245888524424801435509529 : Int) = (278293753174158730009 : Int) * 1116193766523 * 1116193766523 := rfl
  have hBridge6 : (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) = N3.frac (278293753174158730009) (1245888524424801435509529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P01LogY ^ 2) = (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) := pow_two q11EdgeS001G001082P01LogY
  have hBridge8 : (q11EdgeS001G001082P01LogY ^ 2) = N3.frac (278293753174158730009) (1245888524424801435509529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P01LogH3 = N3.frac (1897509702021406479109614962180020371574605893839) (13280260286399166257980285127422648500289381637973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P01LogH4 = N3.frac (169225659412980039742900) (1522752640963646198956091) := rfl
  have hInt19 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1522752640963646198956091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1897180040914166608282897875346092642898483091139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (278293753174158730009 : Int) * (169225659412980039742900 : Int) * (1897180040914166608282897875346092642898483091139 : Int) = (47094443891410118102440976275389810874686100 : Int) * 1245888524424801435509529 * 1522752640963646198956091 := rfl
  have hBridge23 : ((q11EdgeS001G001082P01LogY ^ 2) * q11EdgeS001G001082P01LogH4) = N3.frac (47094443891410118102440976275389810874686100) (1897180040914166608282897875346092642898483091139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1897180040914166608282897875346092642898483091139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13280260286399166257980285127422648500289381637973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1897180040914166608282897875346092642898483091139 + (47094443891410118102440976275389810874686100 : Int) * 7) * (13280260286399166257980285127422648500289381637973 : Int) = (1897509702021406479109614962180020371574605893839 : Int) * 7 * 1897180040914166608282897875346092642898483091139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082P01LogY ^ 2) * q11EdgeS001G001082P01LogH4)) = N3.frac (1897509702021406479109614962180020371574605893839) (13280260286399166257980285127422648500289381637973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13280260286399166257980285127422648500289381637973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13280260286399166257980285127422648500289381637973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1897509702021406479109614962180020371574605893839 : Int) * 13280260286399166257980285127422648500289381637973 = (1897509702021406479109614962180020371574605893839 : Int) * 13280260286399166257980285127422648500289381637973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082P01LogY ^ 2) * q11EdgeS001G001082P01LogH4)) = q11EdgeS001G001082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P01LogY ^ 2) 3 2 q11EdgeS001G001082P01LogH4 q11EdgeS001G001082P01LogH3 q11EdgeS001G001082P01LogH4_exact hBridge32
theorem q11EdgeS001G001082P01LogH2_exact : hsum (q11EdgeS001G001082P01LogY ^ 2) 2 4 = q11EdgeS001G001082P01LogH2 := by
  have hBridge1 : q11EdgeS001G001082P01LogY = N3.frac (16682138747) (1116193766523) := rfl
  have hInt2 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16682138747 : Int) * (16682138747 : Int) * (1245888524424801435509529 : Int) = (278293753174158730009 : Int) * 1116193766523 * 1116193766523 := rfl
  have hBridge6 : (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) = N3.frac (278293753174158730009) (1245888524424801435509529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P01LogY ^ 2) = (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) := pow_two q11EdgeS001G001082P01LogY
  have hBridge8 : (q11EdgeS001G001082P01LogY ^ 2) = N3.frac (278293753174158730009) (1245888524424801435509529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P01LogH2 = N3.frac (16548364217682447741464683886259760200605767939459143007298692660457317472) (82728619460995740787941076055830207861485434484604726123147646139348723585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P01LogH3 = N3.frac (1897509702021406479109614962180020371574605893839) (13280260286399166257980285127422648500289381637973) := rfl
  have hInt19 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13280260286399166257980285127422648500289381637973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16545723892199148157588215211166041572297086896920945224629529227869744717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (278293753174158730009 : Int) * (1897509702021406479109614962180020371574605893839 : Int) * (16545723892199148157588215211166041572297086896920945224629529227869744717 : Int) = (528065096659916775293735018743725661736208507639556533832686517514551 : Int) * 1245888524424801435509529 * 13280260286399166257980285127422648500289381637973 := rfl
  have hBridge23 : ((q11EdgeS001G001082P01LogY ^ 2) * q11EdgeS001G001082P01LogH3) = N3.frac (528065096659916775293735018743725661736208507639556533832686517514551) (16545723892199148157588215211166041572297086896920945224629529227869744717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16545723892199148157588215211166041572297086896920945224629529227869744717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82728619460995740787941076055830207861485434484604726123147646139348723585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16545723892199148157588215211166041572297086896920945224629529227869744717 + (528065096659916775293735018743725661736208507639556533832686517514551 : Int) * 5) * (82728619460995740787941076055830207861485434484604726123147646139348723585 : Int) = (16548364217682447741464683886259760200605767939459143007298692660457317472 : Int) * 5 * 16545723892199148157588215211166041572297086896920945224629529227869744717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082P01LogY ^ 2) * q11EdgeS001G001082P01LogH3)) = N3.frac (16548364217682447741464683886259760200605767939459143007298692660457317472) (82728619460995740787941076055830207861485434484604726123147646139348723585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82728619460995740787941076055830207861485434484604726123147646139348723585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82728619460995740787941076055830207861485434484604726123147646139348723585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16548364217682447741464683886259760200605767939459143007298692660457317472 : Int) * 82728619460995740787941076055830207861485434484604726123147646139348723585 = (16548364217682447741464683886259760200605767939459143007298692660457317472 : Int) * 82728619460995740787941076055830207861485434484604726123147646139348723585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082P01LogY ^ 2) * q11EdgeS001G001082P01LogH3)) = q11EdgeS001G001082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P01LogY ^ 2) 2 3 q11EdgeS001G001082P01LogH3 q11EdgeS001G001082P01LogH2 q11EdgeS001G001082P01LogH3_exact hBridge32
theorem q11EdgeS001G001082P01LogH1_exact : hsum (q11EdgeS001G001082P01LogY ^ 2) 1 5 = q11EdgeS001G001082P01LogH1 := by
  have hBridge1 : q11EdgeS001G001082P01LogY = N3.frac (16682138747) (1116193766523) := rfl
  have hInt2 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16682138747 : Int) * (16682138747 : Int) * (1245888524424801435509529 : Int) = (278293753174158730009 : Int) * 1116193766523 * 1116193766523 := rfl
  have hBridge6 : (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) = N3.frac (278293753174158730009) (1245888524424801435509529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P01LogY ^ 2) = (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) := pow_two q11EdgeS001G001082P01LogY
  have hBridge8 : (q11EdgeS001G001082P01LogY ^ 2) = N3.frac (278293753174158730009) (1245888524424801435509529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P01LogH1 = N3.frac (34361484515707330254549093936887949146533904050168699790349830597726549488996561032967594531264403) (103070637627960895365327052207117137879058925375081286735106048095028747842268483274062560254541465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P01LogH2 = N3.frac (16548364217682447741464683886259760200605767939459143007298692660457317472) (82728619460995740787941076055830207861485434484604726123147646139348723585) := rfl
  have hInt19 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82728619460995740787941076055830207861485434484604726123147646139348723585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (103070637627960895365327052207117137879058925375081286735106048095028747842268483274062560254541465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (278293753174158730009 : Int) * (16548364217682447741464683886259760200605767939459143007298692660457317472 : Int) * (103070637627960895365327052207117137879058925375081286735106048095028747842268483274062560254541465 : Int) = (4605306387031799440076534515569853514262258474937545314481232716966874907066608280074446417248 : Int) * 1245888524424801435509529 * 82728619460995740787941076055830207861485434484604726123147646139348723585 := rfl
  have hBridge23 : ((q11EdgeS001G001082P01LogY ^ 2) * q11EdgeS001G001082P01LogH2) = N3.frac (4605306387031799440076534515569853514262258474937545314481232716966874907066608280074446417248) (103070637627960895365327052207117137879058925375081286735106048095028747842268483274062560254541465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (103070637627960895365327052207117137879058925375081286735106048095028747842268483274062560254541465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (103070637627960895365327052207117137879058925375081286735106048095028747842268483274062560254541465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 103070637627960895365327052207117137879058925375081286735106048095028747842268483274062560254541465 + (4605306387031799440076534515569853514262258474937545314481232716966874907066608280074446417248 : Int) * 3) * (103070637627960895365327052207117137879058925375081286735106048095028747842268483274062560254541465 : Int) = (34361484515707330254549093936887949146533904050168699790349830597726549488996561032967594531264403 : Int) * 3 * 103070637627960895365327052207117137879058925375081286735106048095028747842268483274062560254541465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082P01LogY ^ 2) * q11EdgeS001G001082P01LogH2)) = N3.frac (34361484515707330254549093936887949146533904050168699790349830597726549488996561032967594531264403) (103070637627960895365327052207117137879058925375081286735106048095028747842268483274062560254541465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (103070637627960895365327052207117137879058925375081286735106048095028747842268483274062560254541465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (103070637627960895365327052207117137879058925375081286735106048095028747842268483274062560254541465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34361484515707330254549093936887949146533904050168699790349830597726549488996561032967594531264403 : Int) * 103070637627960895365327052207117137879058925375081286735106048095028747842268483274062560254541465 = (34361484515707330254549093936887949146533904050168699790349830597726549488996561032967594531264403 : Int) * 103070637627960895365327052207117137879058925375081286735106048095028747842268483274062560254541465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082P01LogY ^ 2) * q11EdgeS001G001082P01LogH2)) = q11EdgeS001G001082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P01LogY ^ 2) 1 4 q11EdgeS001G001082P01LogH2 q11EdgeS001G001082P01LogH1 q11EdgeS001G001082P01LogH2_exact hBridge32
theorem q11EdgeS001G001082P01LogH0_exact : hsum (q11EdgeS001G001082P01LogY ^ 2) 0 6 = q11EdgeS001G001082P01LogH0 := by
  have hBridge1 : q11EdgeS001G001082P01LogY = N3.frac (16682138747) (1116193766523) := rfl
  have hInt2 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16682138747 : Int) * (16682138747 : Int) * (1245888524424801435509529 : Int) = (278293753174158730009 : Int) * 1116193766523 * 1116193766523 := rfl
  have hBridge6 : (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) = N3.frac (278293753174158730009) (1245888524424801435509529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P01LogY ^ 2) = (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) := pow_two q11EdgeS001G001082P01LogY
  have hBridge8 : (q11EdgeS001G001082P01LogY ^ 2) = N3.frac (278293753174158730009) (1245888524424801435509529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P01LogH0 = N3.frac (128424087212314127812556653666333091589151672127064407073614937088465331109346904897896822326208979955690852984010002689612) (128414524625823615879666025246609181283748220012743446805693512278747685443571143467501198888610222015700661862938533119985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P01LogH1 = N3.frac (34361484515707330254549093936887949146533904050168699790349830597726549488996561032967594531264403) (103070637627960895365327052207117137879058925375081286735106048095028747842268483274062560254541465) := rfl
  have hInt19 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (103070637627960895365327052207117137879058925375081286735106048095028747842268483274062560254541465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128414524625823615879666025246609181283748220012743446805693512278747685443571143467501198888610222015700661862938533119985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (278293753174158730009 : Int) * (34361484515707330254549093936887949146533904050168699790349830597726549488996561032967594531264403 : Int) * (128414524625823615879666025246609181283748220012743446805693512278747685443571143467501198888610222015700661862938533119985 : Int) = (9562586490511932890628419723910305403452114320960267921424809717645665775761430395623437598757939990191121071469569627 : Int) * 1245888524424801435509529 * 103070637627960895365327052207117137879058925375081286735106048095028747842268483274062560254541465 := rfl
  have hBridge23 : ((q11EdgeS001G001082P01LogY ^ 2) * q11EdgeS001G001082P01LogH1) = N3.frac (9562586490511932890628419723910305403452114320960267921424809717645665775761430395623437598757939990191121071469569627) (128414524625823615879666025246609181283748220012743446805693512278747685443571143467501198888610222015700661862938533119985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128414524625823615879666025246609181283748220012743446805693512278747685443571143467501198888610222015700661862938533119985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128414524625823615879666025246609181283748220012743446805693512278747685443571143467501198888610222015700661862938533119985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128414524625823615879666025246609181283748220012743446805693512278747685443571143467501198888610222015700661862938533119985 + (9562586490511932890628419723910305403452114320960267921424809717645665775761430395623437598757939990191121071469569627 : Int) * 1) * (128414524625823615879666025246609181283748220012743446805693512278747685443571143467501198888610222015700661862938533119985 : Int) = (128424087212314127812556653666333091589151672127064407073614937088465331109346904897896822326208979955690852984010002689612 : Int) * 1 * 128414524625823615879666025246609181283748220012743446805693512278747685443571143467501198888610222015700661862938533119985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082P01LogY ^ 2) * q11EdgeS001G001082P01LogH1)) = N3.frac (128424087212314127812556653666333091589151672127064407073614937088465331109346904897896822326208979955690852984010002689612) (128414524625823615879666025246609181283748220012743446805693512278747685443571143467501198888610222015700661862938533119985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128414524625823615879666025246609181283748220012743446805693512278747685443571143467501198888610222015700661862938533119985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128414524625823615879666025246609181283748220012743446805693512278747685443571143467501198888610222015700661862938533119985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128424087212314127812556653666333091589151672127064407073614937088465331109346904897896822326208979955690852984010002689612 : Int) * 128414524625823615879666025246609181283748220012743446805693512278747685443571143467501198888610222015700661862938533119985 = (128424087212314127812556653666333091589151672127064407073614937088465331109346904897896822326208979955690852984010002689612 : Int) * 128414524625823615879666025246609181283748220012743446805693512278747685443571143467501198888610222015700661862938533119985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082P01LogY ^ 2) * q11EdgeS001G001082P01LogH1)) = q11EdgeS001G001082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P01LogY ^ 2) 0 5 q11EdgeS001G001082P01LogH1 q11EdgeS001G001082P01LogH0 q11EdgeS001G001082P01LogH1_exact hBridge32
theorem q11EdgeS001G001082P01LogP0_exact : (q11EdgeS001G001082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G001082P01LogP0 := by
  have hBridge1 : q11EdgeS001G001082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G001082P01LogP1_exact : (q11EdgeS001G001082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G001082P01LogP1 := by
  have hBridge1 : q11EdgeS001G001082P01LogP1 = N3.frac (278293753174158730009) (1245888524424801435509529) := rfl
  have hBridge2 : q11EdgeS001G001082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082P01LogY = N3.frac (16682138747) (1116193766523) := rfl
  have hInt4 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16682138747 : Int) * (16682138747 : Int) * (1245888524424801435509529 : Int) = (278293753174158730009 : Int) * 1116193766523 * 1116193766523 := rfl
  have hBridge8 : (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) = N3.frac (278293753174158730009) (1245888524424801435509529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P01LogY ^ 2) = (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) := pow_two q11EdgeS001G001082P01LogY
  have hBridge10 : (q11EdgeS001G001082P01LogY ^ 2) = N3.frac (278293753174158730009) (1245888524424801435509529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (278293753174158730009 : Int) * (1245888524424801435509529 : Int) = (278293753174158730009 : Int) * 1 * 1245888524424801435509529 := rfl
  have hBridge15 : (q11EdgeS001G001082P01LogP0 * (q11EdgeS001G001082P01LogY ^ 2)) = N3.frac (278293753174158730009) (1245888524424801435509529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (278293753174158730009 : Int) * 1245888524424801435509529 = (278293753174158730009 : Int) * 1245888524424801435509529 := rfl
  have hBridge19 : (q11EdgeS001G001082P01LogP0 * (q11EdgeS001G001082P01LogY ^ 2)) = q11EdgeS001G001082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P01LogY ^ 2) 0 q11EdgeS001G001082P01LogP0 q11EdgeS001G001082P01LogP1 q11EdgeS001G001082P01LogP0_exact hBridge19
theorem q11EdgeS001G001082P01LogP2_exact : (q11EdgeS001G001082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G001082P01LogP2 := by
  have hBridge1 : q11EdgeS001G001082P01LogP2 = N3.frac (77447413055759582214167930792347757140081) (1552238215293409043140552807101348526007849801841) := rfl
  have hBridge2 : q11EdgeS001G001082P01LogP1 = N3.frac (278293753174158730009) (1245888524424801435509529) := rfl
  have hBridge3 : q11EdgeS001G001082P01LogY = N3.frac (16682138747) (1116193766523) := rfl
  have hInt4 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16682138747 : Int) * (16682138747 : Int) * (1245888524424801435509529 : Int) = (278293753174158730009 : Int) * 1116193766523 * 1116193766523 := rfl
  have hBridge8 : (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) = N3.frac (278293753174158730009) (1245888524424801435509529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P01LogY ^ 2) = (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) := pow_two q11EdgeS001G001082P01LogY
  have hBridge10 : (q11EdgeS001G001082P01LogY ^ 2) = N3.frac (278293753174158730009) (1245888524424801435509529) := hBridge9.trans hBridge8
  have hInt11 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1552238215293409043140552807101348526007849801841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (278293753174158730009 : Int) * (278293753174158730009 : Int) * (1552238215293409043140552807101348526007849801841 : Int) = (77447413055759582214167930792347757140081 : Int) * 1245888524424801435509529 * 1245888524424801435509529 := rfl
  have hBridge15 : (q11EdgeS001G001082P01LogP1 * (q11EdgeS001G001082P01LogY ^ 2)) = N3.frac (77447413055759582214167930792347757140081) (1552238215293409043140552807101348526007849801841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1552238215293409043140552807101348526007849801841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1552238215293409043140552807101348526007849801841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77447413055759582214167930792347757140081 : Int) * 1552238215293409043140552807101348526007849801841 = (77447413055759582214167930792347757140081 : Int) * 1552238215293409043140552807101348526007849801841 := rfl
  have hBridge19 : (q11EdgeS001G001082P01LogP1 * (q11EdgeS001G001082P01LogY ^ 2)) = q11EdgeS001G001082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P01LogY ^ 2) 1 q11EdgeS001G001082P01LogP1 q11EdgeS001G001082P01LogP2 q11EdgeS001G001082P01LogP1_exact hBridge19
theorem q11EdgeS001G001082P01LogP3_exact : (q11EdgeS001G001082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G001082P01LogP3 := by
  have hBridge1 : q11EdgeS001G001082P01LogP3 = N3.frac (21553131252916675500366377973698632089096378692989068871390729) (1933915779607692641796025154551874988969789377562188402878776143517242889) := rfl
  have hBridge2 : q11EdgeS001G001082P01LogP2 = N3.frac (77447413055759582214167930792347757140081) (1552238215293409043140552807101348526007849801841) := rfl
  have hBridge3 : q11EdgeS001G001082P01LogY = N3.frac (16682138747) (1116193766523) := rfl
  have hInt4 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16682138747 : Int) * (16682138747 : Int) * (1245888524424801435509529 : Int) = (278293753174158730009 : Int) * 1116193766523 * 1116193766523 := rfl
  have hBridge8 : (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) = N3.frac (278293753174158730009) (1245888524424801435509529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P01LogY ^ 2) = (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) := pow_two q11EdgeS001G001082P01LogY
  have hBridge10 : (q11EdgeS001G001082P01LogY ^ 2) = N3.frac (278293753174158730009) (1245888524424801435509529) := hBridge9.trans hBridge8
  have hInt11 : (1552238215293409043140552807101348526007849801841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1933915779607692641796025154551874988969789377562188402878776143517242889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77447413055759582214167930792347757140081 : Int) * (278293753174158730009 : Int) * (1933915779607692641796025154551874988969789377562188402878776143517242889 : Int) = (21553131252916675500366377973698632089096378692989068871390729 : Int) * 1552238215293409043140552807101348526007849801841 * 1245888524424801435509529 := rfl
  have hBridge15 : (q11EdgeS001G001082P01LogP2 * (q11EdgeS001G001082P01LogY ^ 2)) = N3.frac (21553131252916675500366377973698632089096378692989068871390729) (1933915779607692641796025154551874988969789377562188402878776143517242889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1933915779607692641796025154551874988969789377562188402878776143517242889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1933915779607692641796025154551874988969789377562188402878776143517242889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21553131252916675500366377973698632089096378692989068871390729 : Int) * 1933915779607692641796025154551874988969789377562188402878776143517242889 = (21553131252916675500366377973698632089096378692989068871390729 : Int) * 1933915779607692641796025154551874988969789377562188402878776143517242889 := rfl
  have hBridge19 : (q11EdgeS001G001082P01LogP2 * (q11EdgeS001G001082P01LogY ^ 2)) = q11EdgeS001G001082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P01LogY ^ 2) 2 q11EdgeS001G001082P01LogP2 q11EdgeS001G001082P01LogP3 q11EdgeS001G001082P01LogP2_exact hBridge19
theorem q11EdgeS001G001082P01LogP4_exact : (q11EdgeS001G001082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G001082P01LogP4 := by
  have hBridge1 : q11EdgeS001G001082P01LogP4 = N3.frac (5998101789029439788005367383559300617143486174318722613766703849576781316256686561) (2409443477017267683864788233413127898471507346430471637963518007416256443066016492120942966989281) := rfl
  have hBridge2 : q11EdgeS001G001082P01LogP3 = N3.frac (21553131252916675500366377973698632089096378692989068871390729) (1933915779607692641796025154551874988969789377562188402878776143517242889) := rfl
  have hBridge3 : q11EdgeS001G001082P01LogY = N3.frac (16682138747) (1116193766523) := rfl
  have hInt4 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16682138747 : Int) * (16682138747 : Int) * (1245888524424801435509529 : Int) = (278293753174158730009 : Int) * 1116193766523 * 1116193766523 := rfl
  have hBridge8 : (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) = N3.frac (278293753174158730009) (1245888524424801435509529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P01LogY ^ 2) = (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) := pow_two q11EdgeS001G001082P01LogY
  have hBridge10 : (q11EdgeS001G001082P01LogY ^ 2) = N3.frac (278293753174158730009) (1245888524424801435509529) := hBridge9.trans hBridge8
  have hInt11 : (1933915779607692641796025154551874988969789377562188402878776143517242889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2409443477017267683864788233413127898471507346430471637963518007416256443066016492120942966989281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21553131252916675500366377973698632089096378692989068871390729 : Int) * (278293753174158730009 : Int) * (2409443477017267683864788233413127898471507346430471637963518007416256443066016492120942966989281 : Int) = (5998101789029439788005367383559300617143486174318722613766703849576781316256686561 : Int) * 1933915779607692641796025154551874988969789377562188402878776143517242889 * 1245888524424801435509529 := rfl
  have hBridge15 : (q11EdgeS001G001082P01LogP3 * (q11EdgeS001G001082P01LogY ^ 2)) = N3.frac (5998101789029439788005367383559300617143486174318722613766703849576781316256686561) (2409443477017267683864788233413127898471507346430471637963518007416256443066016492120942966989281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2409443477017267683864788233413127898471507346430471637963518007416256443066016492120942966989281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2409443477017267683864788233413127898471507346430471637963518007416256443066016492120942966989281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5998101789029439788005367383559300617143486174318722613766703849576781316256686561 : Int) * 2409443477017267683864788233413127898471507346430471637963518007416256443066016492120942966989281 = (5998101789029439788005367383559300617143486174318722613766703849576781316256686561 : Int) * 2409443477017267683864788233413127898471507346430471637963518007416256443066016492120942966989281 := rfl
  have hBridge19 : (q11EdgeS001G001082P01LogP3 * (q11EdgeS001G001082P01LogY ^ 2)) = q11EdgeS001G001082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P01LogY ^ 2) 3 q11EdgeS001G001082P01LogP3 q11EdgeS001G001082P01LogP4 q11EdgeS001G001082P01LogP3_exact hBridge19
theorem q11EdgeS001G001082P01LogP5_exact : (q11EdgeS001G001082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G001082P01LogP5 := by
  have hBridge1 : q11EdgeS001G001082P01LogP5 = N3.frac (1669234258789638816133616155506257241596235888576729019797304201943028096413656820578537350318137709049) (3001897978266006604979205784985669172866841506791405250003224962360335503875689068071456597396083112055340147445316358649) := rfl
  have hBridge2 : q11EdgeS001G001082P01LogP4 = N3.frac (5998101789029439788005367383559300617143486174318722613766703849576781316256686561) (2409443477017267683864788233413127898471507346430471637963518007416256443066016492120942966989281) := rfl
  have hBridge3 : q11EdgeS001G001082P01LogY = N3.frac (16682138747) (1116193766523) := rfl
  have hInt4 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16682138747 : Int) * (16682138747 : Int) * (1245888524424801435509529 : Int) = (278293753174158730009 : Int) * 1116193766523 * 1116193766523 := rfl
  have hBridge8 : (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) = N3.frac (278293753174158730009) (1245888524424801435509529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P01LogY ^ 2) = (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) := pow_two q11EdgeS001G001082P01LogY
  have hBridge10 : (q11EdgeS001G001082P01LogY ^ 2) = N3.frac (278293753174158730009) (1245888524424801435509529) := hBridge9.trans hBridge8
  have hInt11 : (2409443477017267683864788233413127898471507346430471637963518007416256443066016492120942966989281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3001897978266006604979205784985669172866841506791405250003224962360335503875689068071456597396083112055340147445316358649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5998101789029439788005367383559300617143486174318722613766703849576781316256686561 : Int) * (278293753174158730009 : Int) * (3001897978266006604979205784985669172866841506791405250003224962360335503875689068071456597396083112055340147445316358649 : Int) = (1669234258789638816133616155506257241596235888576729019797304201943028096413656820578537350318137709049 : Int) * 2409443477017267683864788233413127898471507346430471637963518007416256443066016492120942966989281 * 1245888524424801435509529 := rfl
  have hBridge15 : (q11EdgeS001G001082P01LogP4 * (q11EdgeS001G001082P01LogY ^ 2)) = N3.frac (1669234258789638816133616155506257241596235888576729019797304201943028096413656820578537350318137709049) (3001897978266006604979205784985669172866841506791405250003224962360335503875689068071456597396083112055340147445316358649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3001897978266006604979205784985669172866841506791405250003224962360335503875689068071456597396083112055340147445316358649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3001897978266006604979205784985669172866841506791405250003224962360335503875689068071456597396083112055340147445316358649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1669234258789638816133616155506257241596235888576729019797304201943028096413656820578537350318137709049 : Int) * 3001897978266006604979205784985669172866841506791405250003224962360335503875689068071456597396083112055340147445316358649 = (1669234258789638816133616155506257241596235888576729019797304201943028096413656820578537350318137709049 : Int) * 3001897978266006604979205784985669172866841506791405250003224962360335503875689068071456597396083112055340147445316358649 := rfl
  have hBridge19 : (q11EdgeS001G001082P01LogP4 * (q11EdgeS001G001082P01LogY ^ 2)) = q11EdgeS001G001082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P01LogY ^ 2) 4 q11EdgeS001G001082P01LogP4 q11EdgeS001G001082P01LogP5 q11EdgeS001G001082P01LogP4_exact hBridge19
theorem q11EdgeS001G001082P01LogP6_exact : (q11EdgeS001G001082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G001082P01LogP6 := by
  have hBridge1 : q11EdgeS001G001082P01LogP6 = N3.frac (464537466805453542254618931082908792042899009754567677692713842280629099547639440496056069866229128596247066422946587151441) (3740030242615629618872346238630601568986033476925340226796589025576895601335863253476822753344711652139408920613590694840584627246734460221066321) := rfl
  have hBridge2 : q11EdgeS001G001082P01LogP5 = N3.frac (1669234258789638816133616155506257241596235888576729019797304201943028096413656820578537350318137709049) (3001897978266006604979205784985669172866841506791405250003224962360335503875689068071456597396083112055340147445316358649) := rfl
  have hBridge3 : q11EdgeS001G001082P01LogY = N3.frac (16682138747) (1116193766523) := rfl
  have hInt4 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16682138747 : Int) * (16682138747 : Int) * (1245888524424801435509529 : Int) = (278293753174158730009 : Int) * 1116193766523 * 1116193766523 := rfl
  have hBridge8 : (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) = N3.frac (278293753174158730009) (1245888524424801435509529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P01LogY ^ 2) = (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) := pow_two q11EdgeS001G001082P01LogY
  have hBridge10 : (q11EdgeS001G001082P01LogY ^ 2) = N3.frac (278293753174158730009) (1245888524424801435509529) := hBridge9.trans hBridge8
  have hInt11 : (3001897978266006604979205784985669172866841506791405250003224962360335503875689068071456597396083112055340147445316358649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3740030242615629618872346238630601568986033476925340226796589025576895601335863253476822753344711652139408920613590694840584627246734460221066321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1669234258789638816133616155506257241596235888576729019797304201943028096413656820578537350318137709049 : Int) * (278293753174158730009 : Int) * (3740030242615629618872346238630601568986033476925340226796589025576895601335863253476822753344711652139408920613590694840584627246734460221066321 : Int) = (464537466805453542254618931082908792042899009754567677692713842280629099547639440496056069866229128596247066422946587151441 : Int) * 3001897978266006604979205784985669172866841506791405250003224962360335503875689068071456597396083112055340147445316358649 * 1245888524424801435509529 := rfl
  have hBridge15 : (q11EdgeS001G001082P01LogP5 * (q11EdgeS001G001082P01LogY ^ 2)) = N3.frac (464537466805453542254618931082908792042899009754567677692713842280629099547639440496056069866229128596247066422946587151441) (3740030242615629618872346238630601568986033476925340226796589025576895601335863253476822753344711652139408920613590694840584627246734460221066321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3740030242615629618872346238630601568986033476925340226796589025576895601335863253476822753344711652139408920613590694840584627246734460221066321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3740030242615629618872346238630601568986033476925340226796589025576895601335863253476822753344711652139408920613590694840584627246734460221066321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (464537466805453542254618931082908792042899009754567677692713842280629099547639440496056069866229128596247066422946587151441 : Int) * 3740030242615629618872346238630601568986033476925340226796589025576895601335863253476822753344711652139408920613590694840584627246734460221066321 = (464537466805453542254618931082908792042899009754567677692713842280629099547639440496056069866229128596247066422946587151441 : Int) * 3740030242615629618872346238630601568986033476925340226796589025576895601335863253476822753344711652139408920613590694840584627246734460221066321 := rfl
  have hBridge19 : (q11EdgeS001G001082P01LogP5 * (q11EdgeS001G001082P01LogY ^ 2)) = q11EdgeS001G001082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P01LogY ^ 2) 5 q11EdgeS001G001082P01LogP5 q11EdgeS001G001082P01LogP6 q11EdgeS001G001082P01LogP5_exact hBridge19
def q11EdgeS001G001082P01LogPositive : QI := ⟨((1557114846709 : Rat) / 1099511627776), ((1557114846711 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G001082P01LogPositive_exact : logPos q11EdgeS001G001082P01LogArgument q11EdgeS001G001082P01LogK = q11EdgeS001G001082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G001082P01LogArgument q11EdgeS001G001082P01LogK q11EdgeS001G001082P01LogDown q11EdgeS001G001082P01LogUp q11EdgeS001G001082P01LogY q11EdgeS001G001082P01LogH0 q11EdgeS001G001082P01LogP6 q11EdgeS001G001082P01LogPositive
    q11EdgeS001G001082P01LogDown_exact q11EdgeS001G001082P01LogUp_exact q11EdgeS001G001082P01LogY_exact q11EdgeS001G001082P01LogH0_exact q11EdgeS001G001082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P01LogDown = N3.frac (566437952635) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G001082P01LogUp = N3.frac (1132875905271) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G001082P01LogY = N3.frac (16682138747) (1116193766523) := rfl
  have hBridge7 : q11EdgeS001G001082P01LogH0 = N3.frac (128424087212314127812556653666333091589151672127064407073614937088465331109346904897896822326208979955690852984010002689612) (128414524625823615879666025246609181283748220012743446805693512278747685443571143467501198888610222015700661862938533119985) := rfl
  have hBridge8 : q11EdgeS001G001082P01LogP6 = N3.frac (464537466805453542254618931082908792042899009754567677692713842280629099547639440496056069866229128596247066422946587151441) (3740030242615629618872346238630601568986033476925340226796589025576895601335863253476822753344711652139408920613590694840584627246734460221066321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (566437952635 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566437952634 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G001082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1116193766523 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116193766522 rfl
  have hInt15 : (0 : Int) * 1116193766523 ≤ (16682138747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16682138747 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G001082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (128414524625823615879666025246609181283748220012743446805693512278747685443571143467501198888610222015700661862938533119985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (143335491918358599039767574647329111991260242103220994948532534391560327700828094602904169830495985236544179007697383264028639835262155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16682138747 : Int) * (128424087212314127812556653666333091589151672127064407073614937088465331109346904897896822326208979955690852984010002689612 : Int) * (143335491918358599039767574647329111991260242103220994948532534391560327700828094602904169830495985236544179007697383264028639835262155 : Int) = (2142388441332652727117361705259794876607686914450741052607332623361454866865420496061728658536225498138176721718033837303950559596164 : Int) * 1116193766523 * 128414524625823615879666025246609181283748220012743446805693512278747685443571143467501198888610222015700661862938533119985 := rfl
  have hBridge21 : (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogH0) = N3.frac (2142388441332652727117361705259794876607686914450741052607332623361454866865420496061728658536225498138176721718033837303950559596164) (143335491918358599039767574647329111991260242103220994948532534391560327700828094602904169830495985236544179007697383264028639835262155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (143335491918358599039767574647329111991260242103220994948532534391560327700828094602904169830495985236544179007697383264028639835262155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (143335491918358599039767574647329111991260242103220994948532534391560327700828094602904169830495985236544179007697383264028639835262155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2142388441332652727117361705259794876607686914450741052607332623361454866865420496061728658536225498138176721718033837303950559596164 : Int) * (143335491918358599039767574647329111991260242103220994948532534391560327700828094602904169830495985236544179007697383264028639835262155 : Int) = (4284776882665305454234723410519589753215373828901482105214665246722909733730840992123457317072450996276353443436067674607901119192328 : Int) * 1 * 143335491918358599039767574647329111991260242103220994948532534391560327700828094602904169830495985236544179007697383264028639835262155 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogH0)) = N3.frac (4284776882665305454234723410519589753215373828901482105214665246722909733730840992123457317072450996276353443436067674607901119192328) (143335491918358599039767574647329111991260242103220994948532534391560327700828094602904169830495985236544179007697383264028639835262155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3740030242615629618872346238630601568986033476925340226796589025576895601335863253476822753344711652139408920613590694840584627246734460221066321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4174598443415069131638243112023262930935834128591065117011331759027561484220628235257963864338701095184852994182589693937576858129864508406171332068372571883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16682138747 : Int) * (464537466805453542254618931082908792042899009754567677692713842280629099547639440496056069866229128596247066422946587151441 : Int) * (4174598443415069131638243112023262930935834128591065117011331759027561484220628235257963864338701095184852994182589693937576858129864508406171332068372571883 : Int) = (7749478474428482848154180209937915429205810856834604416271429147892929549099396082684657863799960052935498905559319951430466262984427 : Int) * 1116193766523 * 3740030242615629618872346238630601568986033476925340226796589025576895601335863253476822753344711652139408920613590694840584627246734460221066321 := rfl
  have hBridge31 : (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogP6) = N3.frac (7749478474428482848154180209937915429205810856834604416271429147892929549099396082684657863799960052935498905559319951430466262984427) (4174598443415069131638243112023262930935834128591065117011331759027561484220628235257963864338701095184852994182589693937576858129864508406171332068372571883) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1116193766523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (16682138747 : Int) * (16682138747 : Int) * (1245888524424801435509529 : Int) = (278293753174158730009 : Int) * 1116193766523 * 1116193766523 := rfl
  have hBridge36 : (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) = N3.frac (278293753174158730009) (1245888524424801435509529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G001082P01LogY ^ 2) = (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogY) := pow_two q11EdgeS001G001082P01LogY
  have hBridge38 : (q11EdgeS001G001082P01LogY ^ 2) = N3.frac (278293753174158730009) (1245888524424801435509529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1245888524424801435509529 - (278293753174158730009 : Int) * 1) * (1245888524424801435509529 : Int) = (1245610230671627276779520 : Int) * 1 * 1245888524424801435509529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G001082P01LogY ^ 2)) = N3.frac (1245610230671627276779520) (1245888524424801435509529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4174598443415069131638243112023262930935834128591065117011331759027561484220628235257963864338701095184852994182589693937576858129864508406171332068372571883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1245888524424801435509529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4173665964588884147736220146875594595509330496015362232833402959018048817907208416648362596884736615209077718979411691300851007512578624008496589860545495040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1245610230671627276779520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (7749478474428482848154180209937915429205810856834604416271429147892929549099396082684657863799960052935498905559319951430466262984427 : Int) * 1245888524424801435509529 * (4173665964588884147736220146875594595509330496015362232833402959018048817907208416648362596884736615209077718979411691300851007512578624008496589860545495040 : Int) = (7749478474428482848154180209937915429205810856834604416271429147892929549099396082684657863799960052935498905559319951430466262984427 : Int) * 4174598443415069131638243112023262930935834128591065117011331759027561484220628235257963864338701095184852994182589693937576858129864508406171332068372571883 * (1245610230671627276779520 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogP6) / ((1 : Rat) - (q11EdgeS001G001082P01LogY ^ 2))) = N3.frac (7749478474428482848154180209937915429205810856834604416271429147892929549099396082684657863799960052935498905559319951430466262984427) (4173665964588884147736220146875594595509330496015362232833402959018048817907208416648362596884736615209077718979411691300851007512578624008496589860545495040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4173665964588884147736220146875594595509330496015362232833402959018048817907208416648362596884736615209077718979411691300851007512578624008496589860545495040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2086832982294442073868110073437797297754665248007681116416701479509024408953604208324181298442368307604538859489705845650425503756289312004248294930272747520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (7749478474428482848154180209937915429205810856834604416271429147892929549099396082684657863799960052935498905559319951430466262984427 : Int) * (2086832982294442073868110073437797297754665248007681116416701479509024408953604208324181298442368307604538859489705845650425503756289312004248294930272747520 : Int) = (7749478474428482848154180209937915429205810856834604416271429147892929549099396082684657863799960052935498905559319951430466262984427 : Int) * 1 * 4173665964588884147736220146875594595509330496015362232833402959018048817907208416648362596884736615209077718979411691300851007512578624008496589860545495040 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogP6) / ((1 : Rat) - (q11EdgeS001G001082P01LogY ^ 2)))) = N3.frac (7749478474428482848154180209937915429205810856834604416271429147892929549099396082684657863799960052935498905559319951430466262984427) (2086832982294442073868110073437797297754665248007681116416701479509024408953604208324181298442368307604538859489705845650425503756289312004248294930272747520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G001082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G001082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G001082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G001082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1132875905271 : Int) * 549755813888 - (566437952635 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G001082P01LogUp - q11EdgeS001G001082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1132875905270 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (566437952635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1132875905270 : Int) = (1 : Int) * 1099511627776 * (566437952635 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G001082P01LogUp - q11EdgeS001G001082P01LogDown) / q11EdgeS001G001082P01LogDown) = N3.frac (1) (1132875905270) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (143335491918358599039767574647329111991260242103220994948532534391560327700828094602904169830495985236544179007697383264028639835262155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2086832982294442073868110073437797297754665248007681116416701479509024408953604208324181298442368307604538859489705845650425503756289312004248294930272747520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (32137227927334407937568895130942078385421844819318289192817202784438975897885504808192391996012471937109898436141470023016552757846855404865423741926200311808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4284776882665305454234723410519589753215373828901482105214665246722909733730840992123457317072450996276353443436067674607901119192328 : Int) * 2086832982294442073868110073437797297754665248007681116416701479509024408953604208324181298442368307604538859489705845650425503756289312004248294930272747520 - (7749478474428482848154180209937915429205810856834604416271429147892929549099396082684657863799960052935498905559319951430466262984427 : Int) * 143335491918358599039767574647329111991260242103220994948532534391560327700828094602904169830495985236544179007697383264028639835262155) * (32137227927334407937568895130942078385421844819318289192817202784438975897885504808192391996012471937109898436141470023016552757846855404865423741926200311808 : Int) = (960689145814773690452624151828914505696658144484880181819091765477443990440053605113036539871466066959308733305882358246884375199500388134279388750389713885 : Int) * 143335491918358599039767574647329111991260242103220994948532534391560327700828094602904169830495985236544179007697383264028639835262155 * 2086832982294442073868110073437797297754665248007681116416701479509024408953604208324181298442368307604538859489705845650425503756289312004248294930272747520 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogP6) / ((1 : Rat) - (q11EdgeS001G001082P01LogY ^ 2))))) = N3.frac (960689145814773690452624151828914505696658144484880181819091765477443990440053605113036539871466066959308733305882358246884375199500388134279388750389713885) (32137227927334407937568895130942078385421844819318289192817202784438975897885504808192391996012471937109898436141470023016552757846855404865423741926200311808) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G001082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (32137227927334407937568895130942078385421844819318289192817202784438975897885504808192391996012471937109898436141470023016552757846855404865423741926200311808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (15324224437396244019302794995757140343390390786799568745049096481532562207167389301391788480764614075236272066183791171558643702433994009430610533679104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((960689145814773690452624151828914505696658144484880181819091765477443990440053605113036539871466066959308733305882358246884375199500388134279388750389713885 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 32137227927334407937568895130942078385421844819318289192817202784438975897885504808192391996012471937109898436141470023016552757846855404865423741926200311808) * (15324224437396244019302794995757140343390390786799568745049096481532562207167389301391788480764614075236272066183791171558643702433994009430610533679104000000000000000000000 : Int) = (21701978208304945621202207981372075492756481868153213927039531850185262496929596648337955537117843031109882017866938258352833435674433360598209919904915690999050226797535361 : Int) * 32137227927334407937568895130942078385421844819318289192817202784438975897885504808192391996012471937109898436141470023016552757846855404865423741926200311808 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogP6) / ((1 : Rat) - (q11EdgeS001G001082P01LogY ^ 2))))) + ((q11EdgeS001G001082P01LogK : Rat) * L2.lo)) = N3.frac (21701978208304945621202207981372075492756481868153213927039531850185262496929596648337955537117843031109882017866938258352833435674433360598209919904915690999050226797535361) (15324224437396244019302794995757140343390390786799568745049096481532562207167389301391788480764614075236272066183791171558643702433994009430610533679104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (143335491918358599039767574647329111991260242103220994948532534391560327700828094602904169830495985236544179007697383264028639835262155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2086832982294442073868110073437797297754665248007681116416701479509024408953604208324181298442368307604538859489705845650425503756289312004248294930272747520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (160686139636672039687844475654710391927109224096591445964086013922194879489427524040961959980062359685549492180707350115082763789234277024327118709631001559040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4284776882665305454234723410519589753215373828901482105214665246722909733730840992123457317072450996276353443436067674607901119192328 : Int) * 2086832982294442073868110073437797297754665248007681116416701479509024408953604208324181298442368307604538859489705845650425503756289312004248294930272747520 + (7749478474428482848154180209937915429205810856834604416271429147892929549099396082684657863799960052935498905559319951430466262984427 : Int) * 143335491918358599039767574647329111991260242103220994948532534391560327700828094602904169830495985236544179007697383264028639835262155) * (160686139636672039687844475654710391927109224096591445964086013922194879489427524040961959980062359685549492180707350115082763789234277024327118709631001559040 : Int) = (4803445729073868452264314178829634514841906466176731348071556522259172481280373825653958210507891641793277103840436985082573942828958075943917235556448171183 : Int) * 143335491918358599039767574647329111991260242103220994948532534391560327700828094602904169830495985236544179007697383264028639835262155 * 2086832982294442073868110073437797297754665248007681116416701479509024408953604208324181298442368307604538859489705845650425503756289312004248294930272747520 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogP6) / ((1 : Rat) - (q11EdgeS001G001082P01LogY ^ 2))))) = N3.frac (4803445729073868452264314178829634514841906466176731348071556522259172481280373825653958210507891641793277103840436985082573942828958075943917235556448171183) (160686139636672039687844475654710391927109224096591445964086013922194879489427524040961959980062359685549492180707350115082763789234277024327118709631001559040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (160686139636672039687844475654710391927109224096591445964086013922194879489427524040961959980062359685549492180707350115082763789234277024327118709631001559040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1132875905270 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (32137227927334407937568895130942078385421844819318289192817202784438975897885504808192391996012471937109898436141470023016552757846855404865423741926200311808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4803445729073868452264314178829634514841906466176731348071556522259172481280373825653958210507891641793277103840436985082573942828958075943917235556448171183 : Int) * 1132875905270 + (1 : Int) * 160686139636672039687844475654710391927109224096591445964086013922194879489427524040961959980062359685549492180707350115082763789234277024327118709631001559040) * (32137227927334407937568895130942078385421844819318289192817202784438975897885504808192391996012471937109898436141470023016552757846855404865423741926200311808 : Int) = (960689145843141517659563903869021219148675209025480836520809290326167966697719420710823108832776831497963407100003196855619146660916231747878866246282765347 : Int) * 160686139636672039687844475654710391927109224096591445964086013922194879489427524040961959980062359685549492180707350115082763789234277024327118709631001559040 * 1132875905270 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogP6) / ((1 : Rat) - (q11EdgeS001G001082P01LogY ^ 2))))) + ((q11EdgeS001G001082P01LogUp - q11EdgeS001G001082P01LogDown) / q11EdgeS001G001082P01LogDown)) = N3.frac (960689145843141517659563903869021219148675209025480836520809290326167966697719420710823108832776831497963407100003196855619146660916231747878866246282765347) (32137227927334407937568895130942078385421844819318289192817202784438975897885504808192391996012471937109898436141470023016552757846855404865423741926200311808) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G001082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (32137227927334407937568895130942078385421844819318289192817202784438975897885504808192391996012471937109898436141470023016552757846855404865423741926200311808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (15324224437396244019302794995757140343390390786799568745049096481532562207167389301391788480764614075236272066183791171558643702433994009430610533679104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((960689145843141517659563903869021219148675209025480836520809290326167966697719420710823108832776831497963407100003196855619146660916231747878866246282765347 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 32137227927334407937568895130942078385421844819318289192817202784438975897885504808192391996012471937109898436141470023016552757846855404865423741926200311808) * (15324224437396244019302794995757140343390390786799568745049096481532562207167389301391788480764614075236272066183791171558643702433994009430610533679104000000000000000000000 : Int) = (21701978208318472455342610874388306805187414320737711765762028462012807927419756742201759648959560643450351119670787374908502537548641230919308525543222672215352548939112319 : Int) * 32137227927334407937568895130942078385421844819318289192817202784438975897885504808192391996012471937109898436141470023016552757846855404865423741926200311808 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogP6) / ((1 : Rat) - (q11EdgeS001G001082P01LogY ^ 2))))) + ((q11EdgeS001G001082P01LogUp - q11EdgeS001G001082P01LogDown) / q11EdgeS001G001082P01LogDown)) + ((q11EdgeS001G001082P01LogK : Rat) * L2.hi)) = N3.frac (21701978208318472455342610874388306805187414320737711765762028462012807927419756742201759648959560643450351119670787374908502537548641230919308525543222672215352548939112319) (15324224437396244019302794995757140343390390786799568745049096481532562207167389301391788480764614075236272066183791171558643702433994009430610533679104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (15324224437396244019302794995757140343390390786799568745049096481532562207167389301391788480764614075236272066183791171558643702433994009430610533679104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1557114846709 : Int) * 15324224437396244019302794995757140343390390786799568745049096481532562207167389301391788480764614075236272066183791171558643702433994009430610533679104000000000000000000000 ≤ (21701978208304945621202207981372075492756481868153213927039531850185262496929596648337955537117843031109882017866938258352833435674433360598209919904915690999050226797535361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2086488550173528770077919761708704697153272730757594777668084559450919744778017003207937796612614091796107092809310080738020512606348624385727797940810536140080358029787136 rfl
  have hInt114 : (21701978208304945621202207981372075492756481868153213927039531850185262496929596648337955537117843031109882017866938258352833435674433360598209919904915690999050226797535361 : Int) * 1099511627776 < ((1557114846709 : Int)+1) * 15324224437396244019302794995757140343390390786799568745049096481532562207167389301391788480764614075236272066183791171558643702433994009430610533679104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13237735887222715249224875234048435646237118056041973967381011922081642462389372298183850684151999983440164973374481090820623189827645385044882735738293463859919641970212863 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogP6) / ((1 : Rat) - (q11EdgeS001G001082P01LogY ^ 2))))) + ((q11EdgeS001G001082P01LogK : Rat) * L2.lo))) = N3.frac (1557114846709) 1099511627776 := root129_rdn_cert (1557114846709 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (15324224437396244019302794995757140343390390786799568745049096481532562207167389301391788480764614075236272066183791171558643702433994009430610533679104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1557114846711 : Int)-1) * 15324224437396244019302794995757140343390390786799568745049096481532562207167389301391788480764614075236272066183791171558643702433994009430610533679104000000000000000000000 < (21701978208318472455342610874388306805187414320737711765762028462012807927419756742201759648959560643450351119670787374908502537548641230919308525543222672215352548939112319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1635175537147639379511197485826928868448038781284200053768278550744943892638835960505038524045327260342635033048803631717644697513802296933917682182929101754087776184172543 rfl
  have hInt118 : (21701978208318472455342610874388306805187414320737711765762028462012807927419756742201759648959560643450351119670787374908502537548641230919308525543222672215352548939112319 : Int) * 1099511627776 ≤ (1557114846711 : Int) * 15324224437396244019302794995757140343390390786799568745049096481532562207167389301391788480764614075236272066183791171558643702433994009430610533679104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13689048900248604639791597509930211474942352005515368691280817930787618314528553340886749956719286814893637033134987539840999004920191712496692851496174898245912223815827456 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogP6) / ((1 : Rat) - (q11EdgeS001G001082P01LogY ^ 2))))) + ((q11EdgeS001G001082P01LogUp - q11EdgeS001G001082P01LogDown) / q11EdgeS001G001082P01LogDown)) + ((q11EdgeS001G001082P01LogK : Rat) * L2.hi))) = N3.frac (1557114846711) 1099511627776 := root129_rup_cert (1557114846711 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G001082P01LogPositive.lo = N3.frac (1557114846709) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G001082P01LogPositive.hi = N3.frac (1557114846711) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1557114846709 : Int) * 1099511627776 = (1557114846709 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogP6) / ((1 : Rat) - (q11EdgeS001G001082P01LogY ^ 2))))) + ((q11EdgeS001G001082P01LogK : Rat) * L2.lo))) = q11EdgeS001G001082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1557114846711 : Int) * 1099511627776 = (1557114846711 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082P01LogY * q11EdgeS001G001082P01LogP6) / ((1 : Rat) - (q11EdgeS001G001082P01LogY ^ 2))))) + ((q11EdgeS001G001082P01LogUp - q11EdgeS001G001082P01LogDown) / q11EdgeS001G001082P01LogDown)) + ((q11EdgeS001G001082P01LogK : Rat) * L2.hi))) = q11EdgeS001G001082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G001082P01LogValue : QI := ⟨((1557114846709 : Rat) / 1099511627776), ((1557114846711 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G001082P01LogValue_exact : logI q11EdgeS001G001082P01LogArgument = q11EdgeS001G001082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G001082P01LogArgument q11EdgeS001G001082P01LogK q11EdgeS001G001082P01LogPositive q11EdgeS001G001082P01LogValue q11EdgeS001G001082P01LogK_exact q11EdgeS001G001082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P01LogArgument = N3.frac (41297396079029773050880893917105469173489) (10020287079659032166389933335175506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10020287079659032166389933335175506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10020287079659032166389933335175506249999 rfl
  have hInt7 : (0 : Int) * 10020287079659032166389933335175506250000 < (41297396079029773050880893917105469173489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41297396079029773050880893917105469173488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G001082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082P01LogPositive.lo = N3.frac (1557114846709) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G001082P01LogPositive.hi = N3.frac (1557114846711) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G001082P01LogValue.lo = N3.frac (1557114846709) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G001082P01LogValue.hi = N3.frac (1557114846711) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1557114846709 : Int) * 1099511627776 = (1557114846709 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G001082P01LogPositive.lo = q11EdgeS001G001082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1557114846711 : Int) * 1099511627776 = (1557114846711 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G001082P01LogPositive.hi = q11EdgeS001G001082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G001082P01AtanMagnitude : Rat := ((203086753120724678567 : Rat) / 7291555795000000000)
def q11EdgeS001G001082P01AtanReduced : Rat := ((7291555795000000000 : Rat) / 203086753120724678567)
def q11EdgeS001G001082P01AtanRatio : Rat := ((7291555795000000000 : Rat) / 203086753120724678567)
def q11EdgeS001G001082P01AtanDown : Rat := ((9869120287 : Rat) / 274877906944)
def q11EdgeS001G001082P01AtanUp : Rat := ((39476481149 : Rat) / 1099511627776)
def q11EdgeS001G001082P01AtanIndex : Nat := 0
theorem q11EdgeS001G001082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G001082P01AtanArgument = q11EdgeS001G001082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G001082P01AtanArgument = N3.frac (203086753120724678567) (7291555795000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7291555795000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7291555794999999999 rfl
  have hInt5 : (0 : Int) * 7291555795000000000 ≤ (203086753120724678567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203086753120724678567 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G001082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G001082P01AtanMagnitude = N3.frac (203086753120724678567) (7291555795000000000) := rfl
  have hInt8 : (7291555795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7291555795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (203086753120724678567 : Int) * 7291555795000000000 = (203086753120724678567 : Int) * 7291555795000000000 := rfl
  have hBridge11 : q11EdgeS001G001082P01AtanArgument = q11EdgeS001G001082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G001082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G001082P01AtanMagnitude = q11EdgeS001G001082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G001082P01AtanMagnitude = N3.frac (203086753120724678567) (7291555795000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7291555795000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7291555794999999999 rfl
  have hInt5 : (1 : Int) * 7291555795000000000 < (203086753120724678567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195795197325724678566 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G001082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7291555795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (203086753120724678567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (203086753120724678567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7291555795000000000 * (203086753120724678567 : Int) = (7291555795000000000 : Int) * 1 * (203086753120724678567 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G001082P01AtanMagnitude) = N3.frac (7291555795000000000) (203086753120724678567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G001082P01AtanReduced = N3.frac (7291555795000000000) (203086753120724678567) := rfl
  have hInt14 : (203086753120724678567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (203086753120724678567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7291555795000000000 : Int) * 203086753120724678567 = (7291555795000000000 : Int) * 203086753120724678567 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G001082P01AtanMagnitude) = q11EdgeS001G001082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G001082P01AtanIndex_exact : atIdx q11EdgeS001G001082P01AtanReduced = q11EdgeS001G001082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G001082P01AtanReduced = N3.frac (7291555795000000000) (203086753120724678567) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (203086753120724678567 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203086753120724678566 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7291555795000000000 : Int) * 8 < (1 : Int) * 203086753120724678567 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144754306760724678566 rfl
  have hBridge13 : q11EdgeS001G001082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G001082P01AtanIndex]
theorem q11EdgeS001G001082P01AtanRatio_exact : (q11EdgeS001G001082P01AtanReduced - (q11EdgeS001G001082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G001082P01AtanReduced * ((q11EdgeS001G001082P01AtanIndex : Rat) / 4)) = q11EdgeS001G001082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G001082P01AtanReduced = N3.frac (7291555795000000000) (203086753120724678567) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G001082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G001082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G001082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G001082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (203086753120724678567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (203086753120724678567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7291555795000000000 : Int) * 1 - (0 : Int) * 203086753120724678567) * (203086753120724678567 : Int) = (7291555795000000000 : Int) * 203086753120724678567 * 1 := rfl
  have hBridge16 : (q11EdgeS001G001082P01AtanReduced - ((q11EdgeS001G001082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (7291555795000000000) (203086753120724678567) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (203086753120724678567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7291555795000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 203086753120724678567 * 1 := rfl
  have hBridge22 : (q11EdgeS001G001082P01AtanReduced * ((q11EdgeS001G001082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G001082P01AtanReduced * ((q11EdgeS001G001082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (203086753120724678567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (203086753120724678567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7291555795000000000 : Int) * 1 * (203086753120724678567 : Int) = (7291555795000000000 : Int) * 203086753120724678567 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082P01AtanReduced - ((q11EdgeS001G001082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082P01AtanReduced * ((q11EdgeS001G001082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7291555795000000000) (203086753120724678567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G001082P01AtanRatio = N3.frac (7291555795000000000) (203086753120724678567) := rfl
  have hInt35 : (203086753120724678567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (203086753120724678567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7291555795000000000 : Int) * 203086753120724678567 = (7291555795000000000 : Int) * 203086753120724678567 := rfl
  have hBridge38 : ((q11EdgeS001G001082P01AtanReduced - ((q11EdgeS001G001082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082P01AtanReduced * ((q11EdgeS001G001082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G001082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G001082P01AtanDown_exact : rdn q11EdgeS001G001082P01AtanRatio = q11EdgeS001G001082P01AtanDown := by
  have hBridge1 : q11EdgeS001G001082P01AtanRatio = N3.frac (7291555795000000000) (203086753120724678567) := rfl
  have hInt2 : 0 < (203086753120724678567 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (39476481148 : Int) * 203086753120724678567 ≤ (7291555795000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201157820371464845084 rfl
  have hInt4 : (7291555795000000000 : Int) * 1099511627776 < ((39476481148 : Int)+1) * 203086753120724678567 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1928932749259833482 rfl
  have hBridge5 : (rdn q11EdgeS001G001082P01AtanRatio) = N3.frac (39476481148) 1099511627776 := root129_rdn_cert (39476481148 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082P01AtanDown = N3.frac (9869120287) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39476481148 : Int) * 274877906944 = (9869120287 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G001082P01AtanRatio) = q11EdgeS001G001082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G001082P01AtanUp_exact : rup q11EdgeS001G001082P01AtanRatio = q11EdgeS001G001082P01AtanUp := by
  have hBridge1 : q11EdgeS001G001082P01AtanRatio = N3.frac (7291555795000000000) (203086753120724678567) := rfl
  have hInt2 : 0 < (203086753120724678567 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((39476481149 : Int)-1) * 203086753120724678567 < (7291555795000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201157820371464845083 rfl
  have hInt4 : (7291555795000000000 : Int) * 1099511627776 ≤ (39476481149 : Int) * 203086753120724678567 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1928932749259833483 rfl
  have hBridge5 : (rup q11EdgeS001G001082P01AtanRatio) = N3.frac (39476481149) 1099511627776 := root129_rup_cert (39476481149 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082P01AtanUp = N3.frac (39476481149) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39476481149 : Int) * 1099511627776 = (39476481149 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G001082P01AtanRatio) = q11EdgeS001G001082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G001082P01AtanH0 : Rat := ((8529333250682119403370816235417463321232666836144769714045763598753156327904815195818424811339108841036271962237048453 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G001082P01AtanH1 : Rat := ((37615335797646189798383489275422129443499442951348831982947737207327219427408515209180888600123 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G001082P01AtanH2 : Rat := ((298656918060768493680746510776437865600002508578327904355531961606741253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G001082P01AtanH3 : Rat := ((564624017809322004363895508080044841888915494079 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G001082P01AtanH4 : Rat := ((830259905167904082949175 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G001082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082P01AtanP1 : Rat := ((97399535239274962369 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G001082P01AtanP2 : Rat := ((9486669464826765201018704446686366092161 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G001082P01AtanP3 : Rat := ((923997196842748265336968951987433575162261758582180860889409 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G001082P01AtanP4 : Rat := ((89996897534876543669487471032056629155506381292023990490207211308080362345649921 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G001082P01AtanP5 : Rat := ((8765655992873625906799607218425685578126091761236613515379010359443313383851171544070004418122822849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G001082P01AtanP6 : Rat := ((853770819773256484920671252279364725778474189040923797079562589567271088974640591307313561277022450627977393814528369281 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G001082P01AtanH6_exact : hsum (-q11EdgeS001G001082P01AtanDown ^ 2) 6 0 = q11EdgeS001G001082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G001082P01AtanDown = N3.frac (9869120287) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9869120287 : Int) * (9869120287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (97399535239274962369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P01AtanDown ^ 2) = (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) := pow_two q11EdgeS001G001082P01AtanDown
  have hBridge8 : (q11EdgeS001G001082P01AtanDown ^ 2) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P01AtanDown ^ 2)) = N3.frac (-97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G001082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G001082P01AtanH5_exact : hsum (-q11EdgeS001G001082P01AtanDown ^ 2) 5 1 = q11EdgeS001G001082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G001082P01AtanDown = N3.frac (9869120287) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9869120287 : Int) * (9869120287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (97399535239274962369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P01AtanDown ^ 2) = (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) := pow_two q11EdgeS001G001082P01AtanDown
  have hBridge8 : (q11EdgeS001G001082P01AtanDown ^ 2) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P01AtanDown ^ 2)) = N3.frac (-97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-97399535239274962369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P01AtanDown ^ 2)) * q11EdgeS001G001082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082P01AtanDown ^ 2)) * q11EdgeS001G001082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082P01AtanDown ^ 2)) * q11EdgeS001G001082P01AtanH6)) = q11EdgeS001G001082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P01AtanDown ^ 2) 5 0 q11EdgeS001G001082P01AtanH6 q11EdgeS001G001082P01AtanH5 q11EdgeS001G001082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d36c3c73671d4579 : q11EdgeS001G001082P01AtanH4 = N3.frac (830259905167904082949175) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G001082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P01AtanH4_exact : hsum (-q11EdgeS001G001082P01AtanDown ^ 2) 4 2 = q11EdgeS001G001082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G001082P01AtanDown = N3.frac (9869120287) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9869120287 : Int) * (9869120287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (97399535239274962369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P01AtanDown ^ 2) = (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) := pow_two q11EdgeS001G001082P01AtanDown
  have hBridge8 : (q11EdgeS001G001082P01AtanDown ^ 2) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P01AtanDown ^ 2)) = N3.frac (-97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P01AtanH4 = N3.frac (830259905167904082949175) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d36c3c73671d4579
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-97399535239274962369 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-97399535239274962369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P01AtanDown ^ 2)) * q11EdgeS001G001082P01AtanH5) = N3.frac (-97399535239274962369) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-97399535239274962369 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830259905167904082949175 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082P01AtanDown ^ 2)) * q11EdgeS001G001082P01AtanH5)) = N3.frac (830259905167904082949175) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830259905167904082949175 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830259905167904082949175 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082P01AtanDown ^ 2)) * q11EdgeS001G001082P01AtanH5)) = q11EdgeS001G001082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P01AtanDown ^ 2) 4 1 q11EdgeS001G001082P01AtanH5 q11EdgeS001G001082P01AtanH4 q11EdgeS001G001082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_827fbe78042c560c : q11EdgeS001G001082P01AtanH3 = N3.frac (564624017809322004363895508080044841888915494079) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G001082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P01AtanH3_exact : hsum (-q11EdgeS001G001082P01AtanDown ^ 2) 3 3 = q11EdgeS001G001082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G001082P01AtanDown = N3.frac (9869120287) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9869120287 : Int) * (9869120287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (97399535239274962369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P01AtanDown ^ 2) = (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) := pow_two q11EdgeS001G001082P01AtanDown
  have hBridge8 : (q11EdgeS001G001082P01AtanDown ^ 2) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P01AtanDown ^ 2)) = N3.frac (-97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P01AtanH3 = N3.frac (564624017809322004363895508080044841888915494079) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_827fbe78042c560c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P01AtanH4 = N3.frac (830259905167904082949175) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d36c3c73671d4579
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-97399535239274962369 : Int) * (830259905167904082949175 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-80866928891158362169390831707890302664595575 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P01AtanDown ^ 2)) * q11EdgeS001G001082P01AtanH4) = N3.frac (-80866928891158362169390831707890302664595575) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-80866928891158362169390831707890302664595575 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564624017809322004363895508080044841888915494079 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082P01AtanDown ^ 2)) * q11EdgeS001G001082P01AtanH4)) = N3.frac (564624017809322004363895508080044841888915494079) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564624017809322004363895508080044841888915494079 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564624017809322004363895508080044841888915494079 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082P01AtanDown ^ 2)) * q11EdgeS001G001082P01AtanH4)) = q11EdgeS001G001082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P01AtanDown ^ 2) 3 2 q11EdgeS001G001082P01AtanH4 q11EdgeS001G001082P01AtanH3 q11EdgeS001G001082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ad999382c76baf41 : q11EdgeS001G001082P01AtanH2 = N3.frac (298656918060768493680746510776437865600002508578327904355531961606741253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G001082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P01AtanH2_exact : hsum (-q11EdgeS001G001082P01AtanDown ^ 2) 2 4 = q11EdgeS001G001082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G001082P01AtanDown = N3.frac (9869120287) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9869120287 : Int) * (9869120287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (97399535239274962369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P01AtanDown ^ 2) = (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) := pow_two q11EdgeS001G001082P01AtanDown
  have hBridge8 : (q11EdgeS001G001082P01AtanDown ^ 2) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P01AtanDown ^ 2)) = N3.frac (-97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P01AtanH2 = N3.frac (298656918060768493680746510776437865600002508578327904355531961606741253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ad999382c76baf41
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P01AtanH3 = N3.frac (564624017809322004363895508080044841888915494079) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_827fbe78042c560c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-97399535239274962369 : Int) * (564624017809322004363895508080044841888915494079 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-54994116919560072504270501687159861857229755760392662988973767313151 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P01AtanDown ^ 2)) * q11EdgeS001G001082P01AtanH3) = N3.frac (-54994116919560072504270501687159861857229755760392662988973767313151) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-54994116919560072504270501687159861857229755760392662988973767313151 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298656918060768493680746510776437865600002508578327904355531961606741253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082P01AtanDown ^ 2)) * q11EdgeS001G001082P01AtanH3)) = N3.frac (298656918060768493680746510776437865600002508578327904355531961606741253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298656918060768493680746510776437865600002508578327904355531961606741253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298656918060768493680746510776437865600002508578327904355531961606741253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082P01AtanDown ^ 2)) * q11EdgeS001G001082P01AtanH3)) = q11EdgeS001G001082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P01AtanDown ^ 2) 2 3 q11EdgeS001G001082P01AtanH3 q11EdgeS001G001082P01AtanH2 q11EdgeS001G001082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d79682782890d4f9 : q11EdgeS001G001082P01AtanH1 = N3.frac (37615335797646189798383489275422129443499442951348831982947737207327219427408515209180888600123) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G001082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P01AtanH1_exact : hsum (-q11EdgeS001G001082P01AtanDown ^ 2) 1 5 = q11EdgeS001G001082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G001082P01AtanDown = N3.frac (9869120287) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9869120287 : Int) * (9869120287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (97399535239274962369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P01AtanDown ^ 2) = (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) := pow_two q11EdgeS001G001082P01AtanDown
  have hBridge8 : (q11EdgeS001G001082P01AtanDown ^ 2) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P01AtanDown ^ 2)) = N3.frac (-97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P01AtanH1 = N3.frac (37615335797646189798383489275422129443499442951348831982947737207327219427408515209180888600123) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d79682782890d4f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P01AtanH2 = N3.frac (298656918060768493680746510776437865600002508578327904355531961606741253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ad999382c76baf41
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-97399535239274962369 : Int) * (298656918060768493680746510776437865600002508578327904355531961606741253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-29089045015113075857387046383178972731692963597669928808138296741746992217947121088294908357 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P01AtanDown ^ 2)) * q11EdgeS001G001082P01AtanH2) = N3.frac (-29089045015113075857387046383178972731692963597669928808138296741746992217947121088294908357) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-29089045015113075857387046383178972731692963597669928808138296741746992217947121088294908357 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37615335797646189798383489275422129443499442951348831982947737207327219427408515209180888600123 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082P01AtanDown ^ 2)) * q11EdgeS001G001082P01AtanH2)) = N3.frac (37615335797646189798383489275422129443499442951348831982947737207327219427408515209180888600123) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37615335797646189798383489275422129443499442951348831982947737207327219427408515209180888600123 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37615335797646189798383489275422129443499442951348831982947737207327219427408515209180888600123 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082P01AtanDown ^ 2)) * q11EdgeS001G001082P01AtanH2)) = q11EdgeS001G001082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P01AtanDown ^ 2) 1 4 q11EdgeS001G001082P01AtanH2 q11EdgeS001G001082P01AtanH1 q11EdgeS001G001082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e98983e8f35a09d9 : q11EdgeS001G001082P01AtanH0 = N3.frac (8529333250682119403370816235417463321232666836144769714045763598753156327904815195818424811339108841036271962237048453) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G001082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P01AtanH0_exact : hsum (-q11EdgeS001G001082P01AtanDown ^ 2) 0 6 = q11EdgeS001G001082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G001082P01AtanDown = N3.frac (9869120287) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9869120287 : Int) * (9869120287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (97399535239274962369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P01AtanDown ^ 2) = (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) := pow_two q11EdgeS001G001082P01AtanDown
  have hBridge8 : (q11EdgeS001G001082P01AtanDown ^ 2) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P01AtanDown ^ 2)) = N3.frac (-97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P01AtanH0 = N3.frac (8529333250682119403370816235417463321232666836144769714045763598753156327904815195818424811339108841036271962237048453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e98983e8f35a09d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P01AtanH1 = N3.frac (37615335797646189798383489275422129443499442951348831982947737207327219427408515209180888600123) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d79682782890d4f9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-97399535239274962369 : Int) * (37615335797646189798383489275422129443499442951348831982947737207327219427408515209180888600123 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-3663716224560001038363386269888043429914199615403579981788691603807793235049477215977224484405702425913411913771387 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P01AtanDown ^ 2)) * q11EdgeS001G001082P01AtanH1) = N3.frac (-3663716224560001038363386269888043429914199615403579981788691603807793235049477215977224484405702425913411913771387) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-3663716224560001038363386269888043429914199615403579981788691603807793235049477215977224484405702425913411913771387 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8529333250682119403370816235417463321232666836144769714045763598753156327904815195818424811339108841036271962237048453 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082P01AtanDown ^ 2)) * q11EdgeS001G001082P01AtanH1)) = N3.frac (8529333250682119403370816235417463321232666836144769714045763598753156327904815195818424811339108841036271962237048453) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8529333250682119403370816235417463321232666836144769714045763598753156327904815195818424811339108841036271962237048453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8529333250682119403370816235417463321232666836144769714045763598753156327904815195818424811339108841036271962237048453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082P01AtanDown ^ 2)) * q11EdgeS001G001082P01AtanH1)) = q11EdgeS001G001082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P01AtanDown ^ 2) 0 5 q11EdgeS001G001082P01AtanH1 q11EdgeS001G001082P01AtanH0 q11EdgeS001G001082P01AtanH1_exact hBridge33
theorem q11EdgeS001G001082P01AtanP0_exact : (q11EdgeS001G001082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G001082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G001082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_69edbc3a104e3eeb : q11EdgeS001G001082P01AtanP1 = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G001082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P01AtanP1_exact : (q11EdgeS001G001082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G001082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G001082P01AtanP1 = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_69edbc3a104e3eeb
  have hBridge2 : q11EdgeS001G001082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082P01AtanDown = N3.frac (9869120287) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9869120287 : Int) * (9869120287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (97399535239274962369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P01AtanDown ^ 2) = (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) := pow_two q11EdgeS001G001082P01AtanDown
  have hBridge10 : (q11EdgeS001G001082P01AtanDown ^ 2) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (97399535239274962369 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (97399535239274962369 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P01AtanP0 * (q11EdgeS001G001082P01AtanDown ^ 2)) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97399535239274962369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (97399535239274962369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P01AtanP0 * (q11EdgeS001G001082P01AtanDown ^ 2)) = q11EdgeS001G001082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P01AtanDown ^ 2) 0 q11EdgeS001G001082P01AtanP0 q11EdgeS001G001082P01AtanP1 q11EdgeS001G001082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_af52345c256fb683 : q11EdgeS001G001082P01AtanP2 = N3.frac (9486669464826765201018704446686366092161) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G001082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P01AtanP2_exact : (q11EdgeS001G001082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G001082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G001082P01AtanP2 = N3.frac (9486669464826765201018704446686366092161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_af52345c256fb683
  have hBridge2 : q11EdgeS001G001082P01AtanP1 = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_69edbc3a104e3eeb
  have hBridge3 : q11EdgeS001G001082P01AtanDown = N3.frac (9869120287) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9869120287 : Int) * (9869120287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (97399535239274962369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P01AtanDown ^ 2) = (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) := pow_two q11EdgeS001G001082P01AtanDown
  have hBridge10 : (q11EdgeS001G001082P01AtanDown ^ 2) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97399535239274962369 : Int) * (97399535239274962369 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (9486669464826765201018704446686366092161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P01AtanP1 * (q11EdgeS001G001082P01AtanDown ^ 2)) = N3.frac (9486669464826765201018704446686366092161) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9486669464826765201018704446686366092161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (9486669464826765201018704446686366092161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P01AtanP1 * (q11EdgeS001G001082P01AtanDown ^ 2)) = q11EdgeS001G001082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P01AtanDown ^ 2) 1 q11EdgeS001G001082P01AtanP1 q11EdgeS001G001082P01AtanP2 q11EdgeS001G001082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_17915cc523e51f0a : q11EdgeS001G001082P01AtanP3 = N3.frac (923997196842748265336968951987433575162261758582180860889409) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G001082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P01AtanP3_exact : (q11EdgeS001G001082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G001082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G001082P01AtanP3 = N3.frac (923997196842748265336968951987433575162261758582180860889409) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_17915cc523e51f0a
  have hBridge2 : q11EdgeS001G001082P01AtanP2 = N3.frac (9486669464826765201018704446686366092161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_af52345c256fb683
  have hBridge3 : q11EdgeS001G001082P01AtanDown = N3.frac (9869120287) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9869120287 : Int) * (9869120287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (97399535239274962369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P01AtanDown ^ 2) = (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) := pow_two q11EdgeS001G001082P01AtanDown
  have hBridge10 : (q11EdgeS001G001082P01AtanDown ^ 2) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9486669464826765201018704446686366092161 : Int) * (97399535239274962369 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (923997196842748265336968951987433575162261758582180860889409 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P01AtanP2 * (q11EdgeS001G001082P01AtanDown ^ 2)) = N3.frac (923997196842748265336968951987433575162261758582180860889409) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (923997196842748265336968951987433575162261758582180860889409 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (923997196842748265336968951987433575162261758582180860889409 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P01AtanP2 * (q11EdgeS001G001082P01AtanDown ^ 2)) = q11EdgeS001G001082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P01AtanDown ^ 2) 2 q11EdgeS001G001082P01AtanP2 q11EdgeS001G001082P01AtanP3 q11EdgeS001G001082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5b885cce91fa01a2 : q11EdgeS001G001082P01AtanP4 = N3.frac (89996897534876543669487471032056629155506381292023990490207211308080362345649921) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G001082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P01AtanP4_exact : (q11EdgeS001G001082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G001082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G001082P01AtanP4 = N3.frac (89996897534876543669487471032056629155506381292023990490207211308080362345649921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5b885cce91fa01a2
  have hBridge2 : q11EdgeS001G001082P01AtanP3 = N3.frac (923997196842748265336968951987433575162261758582180860889409) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_17915cc523e51f0a
  have hBridge3 : q11EdgeS001G001082P01AtanDown = N3.frac (9869120287) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9869120287 : Int) * (9869120287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (97399535239274962369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P01AtanDown ^ 2) = (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) := pow_two q11EdgeS001G001082P01AtanDown
  have hBridge10 : (q11EdgeS001G001082P01AtanDown ^ 2) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (923997196842748265336968951987433575162261758582180860889409 : Int) * (97399535239274962369 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (89996897534876543669487471032056629155506381292023990490207211308080362345649921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P01AtanP3 * (q11EdgeS001G001082P01AtanDown ^ 2)) = N3.frac (89996897534876543669487471032056629155506381292023990490207211308080362345649921) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89996897534876543669487471032056629155506381292023990490207211308080362345649921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (89996897534876543669487471032056629155506381292023990490207211308080362345649921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P01AtanP3 * (q11EdgeS001G001082P01AtanDown ^ 2)) = q11EdgeS001G001082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P01AtanDown ^ 2) 3 q11EdgeS001G001082P01AtanP3 q11EdgeS001G001082P01AtanP4 q11EdgeS001G001082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5e09efe2d22e473e : q11EdgeS001G001082P01AtanP5 = N3.frac (8765655992873625906799607218425685578126091761236613515379010359443313383851171544070004418122822849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G001082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P01AtanP5_exact : (q11EdgeS001G001082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G001082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G001082P01AtanP5 = N3.frac (8765655992873625906799607218425685578126091761236613515379010359443313383851171544070004418122822849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5e09efe2d22e473e
  have hBridge2 : q11EdgeS001G001082P01AtanP4 = N3.frac (89996897534876543669487471032056629155506381292023990490207211308080362345649921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5b885cce91fa01a2
  have hBridge3 : q11EdgeS001G001082P01AtanDown = N3.frac (9869120287) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9869120287 : Int) * (9869120287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (97399535239274962369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P01AtanDown ^ 2) = (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) := pow_two q11EdgeS001G001082P01AtanDown
  have hBridge10 : (q11EdgeS001G001082P01AtanDown ^ 2) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89996897534876543669487471032056629155506381292023990490207211308080362345649921 : Int) * (97399535239274962369 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (8765655992873625906799607218425685578126091761236613515379010359443313383851171544070004418122822849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P01AtanP4 * (q11EdgeS001G001082P01AtanDown ^ 2)) = N3.frac (8765655992873625906799607218425685578126091761236613515379010359443313383851171544070004418122822849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8765655992873625906799607218425685578126091761236613515379010359443313383851171544070004418122822849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (8765655992873625906799607218425685578126091761236613515379010359443313383851171544070004418122822849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P01AtanP4 * (q11EdgeS001G001082P01AtanDown ^ 2)) = q11EdgeS001G001082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P01AtanDown ^ 2) 4 q11EdgeS001G001082P01AtanP4 q11EdgeS001G001082P01AtanP5 q11EdgeS001G001082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_51f6a035bba4cc4b : q11EdgeS001G001082P01AtanP6 = N3.frac (853770819773256484920671252279364725778474189040923797079562589567271088974640591307313561277022450627977393814528369281) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G001082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P01AtanP6_exact : (q11EdgeS001G001082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G001082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G001082P01AtanP6 = N3.frac (853770819773256484920671252279364725778474189040923797079562589567271088974640591307313561277022450627977393814528369281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_51f6a035bba4cc4b
  have hBridge2 : q11EdgeS001G001082P01AtanP5 = N3.frac (8765655992873625906799607218425685578126091761236613515379010359443313383851171544070004418122822849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5e09efe2d22e473e
  have hBridge3 : q11EdgeS001G001082P01AtanDown = N3.frac (9869120287) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9869120287 : Int) * (9869120287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (97399535239274962369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P01AtanDown ^ 2) = (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanDown) := pow_two q11EdgeS001G001082P01AtanDown
  have hBridge10 : (q11EdgeS001G001082P01AtanDown ^ 2) = N3.frac (97399535239274962369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8765655992873625906799607218425685578126091761236613515379010359443313383851171544070004418122822849 : Int) * (97399535239274962369 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (853770819773256484920671252279364725778474189040923797079562589567271088974640591307313561277022450627977393814528369281 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P01AtanP5 * (q11EdgeS001G001082P01AtanDown ^ 2)) = N3.frac (853770819773256484920671252279364725778474189040923797079562589567271088974640591307313561277022450627977393814528369281) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (853770819773256484920671252279364725778474189040923797079562589567271088974640591307313561277022450627977393814528369281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (853770819773256484920671252279364725778474189040923797079562589567271088974640591307313561277022450627977393814528369281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P01AtanP5 * (q11EdgeS001G001082P01AtanDown ^ 2)) = q11EdgeS001G001082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P01AtanDown ^ 2) 5 q11EdgeS001G001082P01AtanP5 q11EdgeS001G001082P01AtanP6 q11EdgeS001G001082P01AtanP5_exact hBridge19
def q11EdgeS001G001082P01AtanSeries : QI := ⟨((6360235490097867317901482383093938936951975939014341042434306469482005841124655777933525698818673685316296919812640280096588494082309733205677638083661 : Rat) / (3465 * 2 ^ 494)), ((6360235490259051077892964685669769566559789074844054989665098676737698572658365789933810123227603496819385816199864951389371095424803227627027131603891 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS001G001082P01AtanShifted : QI := ⟨((6360235490097867317901482383093938936951975939014341042434306469482005841124655777933525698818673685316296919812640280096588494082309733205677638083661 : Rat) / (3465 * 2 ^ 494)), ((6360235490259051077892964685669769566559789074844054989665098676737698572658365789933810123227603496819385816199864951389371095424803227627027131603891 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS001G001082P01AtanPositive : QI := ⟨((5188401246453923418038687789902703952099648430463190533277540508776453970244188863242156905726137239325803959848794646092248316068004751863052091834446836651170464601 : Rat) / (66089630126953125 * 2 ^ 494)), ((5188401246456997754298102450728032128774753093892045430280393671277330287356621421695324499558416234422353454031360057566171402677973164343764343663043483566442020007 : Rat) / (66089630126953125 * 2 ^ 494))⟩
def q11EdgeS001G001082P01AtanValue : QI := ⟨((1687649294599 : Rat) / 1099511627776), ((1687649294601 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a6de21fd649d2681 : q11EdgeS001G001082P01AtanSeries.lo = N3.frac (6360235490097867317901482383093938936951975939014341042434306469482005841124655777933525698818673685316296919812640280096588494082309733205677638083661) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G001082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30051b91d8ca8c8d : q11EdgeS001G001082P01AtanSeries.hi = N3.frac (6360235490259051077892964685669769566559789074844054989665098676737698572658365789933810123227603496819385816199864951389371095424803227627027131603891) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G001082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P01AtanSeries_exact : atser q11EdgeS001G001082P01AtanRatio = q11EdgeS001G001082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G001082P01AtanRatio q11EdgeS001G001082P01AtanDown q11EdgeS001G001082P01AtanUp q11EdgeS001G001082P01AtanH0 q11EdgeS001G001082P01AtanP6 q11EdgeS001G001082P01AtanSeries
    q11EdgeS001G001082P01AtanDown_exact q11EdgeS001G001082P01AtanUp_exact q11EdgeS001G001082P01AtanH0_exact q11EdgeS001G001082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P01AtanDown = N3.frac (9869120287) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G001082P01AtanUp = N3.frac (39476481149) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G001082P01AtanH0 = N3.frac (8529333250682119403370816235417463321232666836144769714045763598753156327904815195818424811339108841036271962237048453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e98983e8f35a09d9
  have hBridge7 : q11EdgeS001G001082P01AtanP6 = N3.frac (853770819773256484920671252279364725778474189040923797079562589567271088974640591307313561277022450627977393814528369281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_51f6a035bba4cc4b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (9869120287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9869120287 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G001082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9869120287 : Int) * (8529333250682119403370816235417463321232666836144769714045763598753156327904815195818424811339108841036271962237048453 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (84177015818890561191963258692707455177655710119708451653832234378860903021007835854037493873970946699572129725362952790504266011 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanH0) = N3.frac (84177015818890561191963258692707455177655710119708451653832234378860903021007835854037493873970946699572129725362952790504266011) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9869120287 : Int) * (853770819773256484920671252279364725778474189040923797079562589567271088974640591307313561277022450627977393814528369281 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (8425966917872866315384906241527973406652531486969654118978982505784609655428207488204684119069279894447027587072350244608144703647 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanP6) = N3.frac (8425966917872866315384906241527973406652531486969654118978982505784609655428207488204684119069279894447027587072350244608144703647) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8425966917872866315384906241527973406652531486969654118978982505784609655428207488204684119069279894447027587072350244608144703647 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (648151301374835870414223557040613338973271652843819547613767885060354588879092883708052624543790761111309814390180788046780361819 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanP6) / (13 : Rat)) = N3.frac (648151301374835870414223557040613338973271652843819547613767885060354588879092883708052624543790761111309814390180788046780361819) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((84177015818890561191963258692707455177655710119708451653832234378860903021007835854037493873970946699572129725362952790504266011 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (648151301374835870414223557040613338973271652843819547613767885060354588879092883708052624543790761111309814390180788046780361819 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (6360235490097867317901482383093938936951975939014341042434306469482005841124655777933525698818673685316296919812640280096588494082309733205677638083661 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanH0) - ((q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanP6) / (13 : Rat))) = N3.frac (6360235490097867317901482383093938936951975939014341042434306469482005841124655777933525698818673685316296919812640280096588494082309733205677638083661) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((84177015818890561191963258692707455177655710119708451653832234378860903021007835854037493873970946699572129725362952790504266011 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (648151301374835870414223557040613338973271652843819547613767885060354588879092883708052624543790761111309814390180788046780361819 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (6360235490097867322393170901621551518922545189305791481519079023689675306088067221401782999750787369413101607901110254597965507806262594369865545489331 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanH0) + ((q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanP6) / (13 : Rat))) = N3.frac (6360235490097867322393170901621551518922545189305791481519079023689675306088067221401782999750787369413101607901110254597965507806262594369865545489331) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((39476481149 : Int) * 274877906944 - (9869120287 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G001082P01AtanUp - q11EdgeS001G001082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((6360235490097867322393170901621551518922545189305791481519079023689675306088067221401782999750787369413101607901110254597965507806262594369865545489331 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (6360235490259051077892964685669769566559789074844054989665098676737698572658365789933810123227603496819385816199864951389371095424803227627027131603891 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanH0) + ((q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G001082P01AtanUp - q11EdgeS001G001082P01AtanDown)) = N3.frac (6360235490259051077892964685669769566559789074844054989665098676737698572658365789933810123227603496819385816199864951389371095424803227627027131603891) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G001082P01AtanSeries.lo = N3.frac (6360235490097867317901482383093938936951975939014341042434306469482005841124655777933525698818673685316296919812640280096588494082309733205677638083661) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a6de21fd649d2681
  have hBridge52 : q11EdgeS001G001082P01AtanSeries.hi = N3.frac (6360235490259051077892964685669769566559789074844054989665098676737698572658365789933810123227603496819385816199864951389371095424803227627027131603891) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_30051b91d8ca8c8d
  have hInt53 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (6360235490097867317901482383093938936951975939014341042434306469482005841124655777933525698818673685316296919812640280096588494082309733205677638083661 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (6360235490097867317901482383093938936951975939014341042434306469482005841124655777933525698818673685316296919812640280096588494082309733205677638083661 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanH0) - ((q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanP6) / (13 : Rat))) = q11EdgeS001G001082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (6360235490259051077892964685669769566559789074844054989665098676737698572658365789933810123227603496819385816199864951389371095424803227627027131603891 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (6360235490259051077892964685669769566559789074844054989665098676737698572658365789933810123227603496819385816199864951389371095424803227627027131603891 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanH0) + ((q11EdgeS001G001082P01AtanDown * q11EdgeS001G001082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G001082P01AtanUp - q11EdgeS001G001082P01AtanDown)) = q11EdgeS001G001082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_678f2b45376669d1 : q11EdgeS001G001082P01AtanShifted.lo = N3.frac (6360235490097867317901482383093938936951975939014341042434306469482005841124655777933525698818673685316296919812640280096588494082309733205677638083661) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G001082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28eebcb87ae38c56 : q11EdgeS001G001082P01AtanShifted.hi = N3.frac (6360235490259051077892964685669769566559789074844054989665098676737698572658365789933810123227603496819385816199864951389371095424803227627027131603891) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G001082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P01AtanShifted_exact : atanS q11EdgeS001G001082P01AtanReduced = q11EdgeS001G001082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G001082P01AtanReduced q11EdgeS001G001082P01AtanRatio q11EdgeS001G001082P01AtanIndex q11EdgeS001G001082P01AtanSeries q11EdgeS001G001082P01AtanShifted
    q11EdgeS001G001082P01AtanIndex_exact q11EdgeS001G001082P01AtanRatio_exact q11EdgeS001G001082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P01AtanSeries.lo = N3.frac (6360235490097867317901482383093938936951975939014341042434306469482005841124655777933525698818673685316296919812640280096588494082309733205677638083661) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a6de21fd649d2681
  have hBridge5 : q11EdgeS001G001082P01AtanSeries.hi = N3.frac (6360235490259051077892964685669769566559789074844054989665098676737698572658365789933810123227603496819385816199864951389371095424803227627027131603891) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_30051b91d8ca8c8d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (6360235490097867317901482383093938936951975939014341042434306469482005841124655777933525698818673685316296919812640280096588494082309733205677638083661 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (6360235490097867317901482383093938936951975939014341042434306469482005841124655777933525698818673685316296919812640280096588494082309733205677638083661 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G001082P01AtanSeries.lo) = N3.frac (6360235490097867317901482383093938936951975939014341042434306469482005841124655777933525698818673685316296919812640280096588494082309733205677638083661) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (6360235490259051077892964685669769566559789074844054989665098676737698572658365789933810123227603496819385816199864951389371095424803227627027131603891 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (6360235490259051077892964685669769566559789074844054989665098676737698572658365789933810123227603496819385816199864951389371095424803227627027131603891 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G001082P01AtanSeries.hi) = N3.frac (6360235490259051077892964685669769566559789074844054989665098676737698572658365789933810123227603496819385816199864951389371095424803227627027131603891) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G001082P01AtanShifted.lo = N3.frac (6360235490097867317901482383093938936951975939014341042434306469482005841124655777933525698818673685316296919812640280096588494082309733205677638083661) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_678f2b45376669d1
  have hBridge17 : q11EdgeS001G001082P01AtanShifted.hi = N3.frac (6360235490259051077892964685669769566559789074844054989665098676737698572658365789933810123227603496819385816199864951389371095424803227627027131603891) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_28eebcb87ae38c56
  have hInt18 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (6360235490097867317901482383093938936951975939014341042434306469482005841124655777933525698818673685316296919812640280096588494082309733205677638083661 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (6360235490097867317901482383093938936951975939014341042434306469482005841124655777933525698818673685316296919812640280096588494082309733205677638083661 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G001082P01AtanSeries.lo) = q11EdgeS001G001082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (6360235490259051077892964685669769566559789074844054989665098676737698572658365789933810123227603496819385816199864951389371095424803227627027131603891 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (6360235490259051077892964685669769566559789074844054989665098676737698572658365789933810123227603496819385816199864951389371095424803227627027131603891 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G001082P01AtanSeries.hi) = q11EdgeS001G001082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G001082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8ffcb1a612261bb6 : q11EdgeS001G001082P01AtanPositive.lo = N3.frac (5188401246453923418038687789902703952099648430463190533277540508776453970244188863242156905726137239325803959848794646092248316068004751863052091834446836651170464601) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G001082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ac9311dbea1f930 : q11EdgeS001G001082P01AtanPositive.hi = N3.frac (5188401246456997754298102450728032128774753093892045430280393671277330287356621421695324499558416234422353454031360057566171402677973164343764343663043483566442020007) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G001082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P01AtanPositive_exact : atanP q11EdgeS001G001082P01AtanMagnitude = q11EdgeS001G001082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G001082P01AtanMagnitude q11EdgeS001G001082P01AtanReduced q11EdgeS001G001082P01AtanShifted q11EdgeS001G001082P01AtanPositive
    q11EdgeS001G001082P01AtanReduced_exact q11EdgeS001G001082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P01AtanMagnitude = N3.frac (203086753120724678567) (7291555795000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7291555795000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7291555794999999999 rfl
  have hInt7 : (1 : Int) * 7291555795000000000 < (203086753120724678567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195795197325724678566 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G001082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G001082P01AtanShifted.lo = N3.frac (6360235490097867317901482383093938936951975939014341042434306469482005841124655777933525698818673685316296919812640280096588494082309733205677638083661) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_678f2b45376669d1
  have hBridge24 : q11EdgeS001G001082P01AtanShifted.hi = N3.frac (6360235490259051077892964685669769566559789074844054989665098676737698572658365789933810123227603496819385816199864951389371095424803227627027131603891) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_28eebcb87ae38c56
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (6360235490259051077892964685669769566559789074844054989665098676737698572658365789933810123227603496819385816199864951389371095424803227627027131603891 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5188401246453923418038687789902703952099648430463190533277540508776453970244188863242156905726137239325803959848794646092248316068004751863052091834446836651170464601 : Int) * 100000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082P01AtanShifted.hi) = N3.frac (5188401246453923418038687789902703952099648430463190533277540508776453970244188863242156905726137239325803959848794646092248316068004751863052091834446836651170464601) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (6360235490097867317901482383093938936951975939014341042434306469482005841124655777933525698818673685316296919812640280096588494082309733205677638083661 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5188401246456997754298102450728032128774753093892045430280393671277330287356621421695324499558416234422353454031360057566171402677973164343764343663043483566442020007 : Int) * 200000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082P01AtanShifted.lo) = N3.frac (5188401246456997754298102450728032128774753093892045430280393671277330287356621421695324499558416234422353454031360057566171402677973164343764343663043483566442020007) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G001082P01AtanPositive.lo = N3.frac (5188401246453923418038687789902703952099648430463190533277540508776453970244188863242156905726137239325803959848794646092248316068004751863052091834446836651170464601) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ffcb1a612261bb6
  have hBridge46 : q11EdgeS001G001082P01AtanPositive.hi = N3.frac (5188401246456997754298102450728032128774753093892045430280393671277330287356621421695324499558416234422353454031360057566171402677973164343764343663043483566442020007) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ac9311dbea1f930
  have hInt47 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (5188401246453923418038687789902703952099648430463190533277540508776453970244188863242156905726137239325803959848794646092248316068004751863052091834446836651170464601 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5188401246453923418038687789902703952099648430463190533277540508776453970244188863242156905726137239325803959848794646092248316068004751863052091834446836651170464601 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082P01AtanShifted.hi) = q11EdgeS001G001082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (5188401246456997754298102450728032128774753093892045430280393671277330287356621421695324499558416234422353454031360057566171402677973164343764343663043483566442020007 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5188401246456997754298102450728032128774753093892045430280393671277330287356621421695324499558416234422353454031360057566171402677973164343764343663043483566442020007 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082P01AtanShifted.lo) = q11EdgeS001G001082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G001082P01AtanValue_exact : atanI q11EdgeS001G001082P01AtanArgument = q11EdgeS001G001082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G001082P01AtanArgument q11EdgeS001G001082P01AtanMagnitude q11EdgeS001G001082P01AtanPositive q11EdgeS001G001082P01AtanValue
    q11EdgeS001G001082P01AtanMagnitude_exact q11EdgeS001G001082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P01AtanArgument = N3.frac (203086753120724678567) (7291555795000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7291555795000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7291555794999999999 rfl
  have hInt7 : (0 : Int) * 7291555795000000000 ≤ (203086753120724678567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203086753120724678567 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G001082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082P01AtanPositive.lo = N3.frac (5188401246453923418038687789902703952099648430463190533277540508776453970244188863242156905726137239325803959848794646092248316068004751863052091834446836651170464601) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ffcb1a612261bb6
  have hBridge10 : q11EdgeS001G001082P01AtanPositive.hi = N3.frac (5188401246456997754298102450728032128774753093892045430280393671277330287356621421695324499558416234422353454031360057566171402677973164343764343663043483566442020007) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ac9311dbea1f930
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1687649294599 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) ≤ (5188401246453923418038687789902703952099648430463190533277540508776453970244188863242156905726137239325803959848794646092248316068004751863052091834446836651170464601 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 813564128953687370687062100740474091452310749484516173882750397180704414060222481265820498566363426937187093007942354441537339374348462633125086062414229099696357376 rfl
  have hInt13 : (5188401246453923418038687789902703952099648430463190533277540508776453970244188863242156905726137239325803959848794646092248316068004751863052091834446836651170464601 : Int) * 1099511627776 < ((1687649294599 : Int)+1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2566704223185347967355823649644938798991093176869897900406930498163643421880554979270698453657073973084313005846955754412439921790880883800092245137585770900303642623 rfl
  have hBridge14 : (rdn q11EdgeS001G001082P01AtanPositive.lo) = N3.frac (1687649294599) 1099511627776 := root129_rdn_cert (1687649294599 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1687649294601 : Int)-1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) < (5188401246456997754298102450728032128774753093892045430280393671277330287356621421695324499558416234422353454031360057566171402677973164343764343663043483566442020007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 813564241734444761659699495797505182837772194446006517241031956575042929982014778591597376723582656537625083441444580740158912819641328126639550408171266622128914431 rfl
  have hInt17 : (5188401246456997754298102450728032128774753093892045430280393671277330287356621421695324499558416234422353454031360057566171402677973164343764343663043483566442020007 : Int) * 1099511627776 ≤ (1687649294601 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2566704110404590576383186254587907707605631731908407557048648938769304905958762681944921575499854743483875015413453528113818348345588018306577780791828733377871085568 rfl
  have hBridge18 : (rup q11EdgeS001G001082P01AtanPositive.hi) = N3.frac (1687649294601) 1099511627776 := root129_rup_cert (1687649294601 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G001082P01AtanValue.lo = N3.frac (1687649294599) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G001082P01AtanValue.hi = N3.frac (1687649294601) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1687649294599 : Int) * 1099511627776 = (1687649294599 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G001082P01AtanPositive.lo) = q11EdgeS001G001082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1687649294601 : Int) * 1099511627776 = (1687649294601 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G001082P01AtanPositive.hi) = q11EdgeS001G001082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G001082P01 : EV := ⟨⟨((-528224048131 : Rat) / 1099511627776), ((-515843797 : Rat) / 1073741824)⟩, ⟨((1557114846709 : Rat) / 2199023255552), ((1557114846711 : Rat) / 2199023255552)⟩, ⟨((1687649294599 : Rat) / 1099511627776), ((1687649294601 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G001082P01AtU_exact : edge q11EdgeS001G001082P01U q11EdgeS001G001082Y = q11EdgeS001G001082P01 := by
  refine q11Edge082_exact q11EdgeS001G001082P01U q11EdgeS001G001082Y q11EdgeS001G001082P01LogArgument q11EdgeS001G001082P01AtanArgument q11EdgeS001G001082P01LogValue q11EdgeS001G001082P01AtanValue q11EdgeS001G001082P01
    q11EdgeS001G001082P01LogArgument_exact q11EdgeS001G001082P01AtanArgument_exact q11EdgeS001G001082P01LogValue_exact q11EdgeS001G001082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P01U = N3.frac (203086753120724678567) (100101384004713102500) := rfl
  have hBridge5 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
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
  have hInt17 : 0 < (100101384004713102500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100101384004713102499 rfl
  have hInt18 : (0 : Int) * 100101384004713102500 ≤ (203086753120724678567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203086753120724678567 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G001082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40040553601885241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40040553601885240 rfl
  have hInt22 : (0 : Int) * 40040553601885241 ≤ (2916622318000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2916622318000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G001082P01LogValue.lo = N3.frac (1557114846709) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G001082P01LogValue.hi = N3.frac (1557114846711) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1557114846709 : Int) * (2199023255552 : Int) = (1557114846709 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P01LogValue.lo) = N3.frac (1557114846709) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1557114846711 : Int) * (2199023255552 : Int) = (1557114846711 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P01LogValue.hi) = N3.frac (1557114846711) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G001082P01AtanValue.lo = N3.frac (1687649294599) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G001082P01AtanValue.hi = N3.frac (1687649294601) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1557114846709 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-641908408843 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P01LogValue.lo) - (1 : Rat)) = N3.frac (-641908408843) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (100101384004713102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (203086753120724678567 : Int) * (-641908408843 : Int) * (220125271339305105971300270080000 : Int) = (-130363094552815543106025595367981 : Int) * 100101384004713102500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P01LogValue.lo) - (1 : Rat))) = N3.frac (-130363094552815543106025595367981) (220125271339305105971300270080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2916622318000000 : Int) * (1687649294599 : Int) * (343945736467664228080156672 : Int) = (38454965606128127035015625 : Int) * 40040553601885241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G001082Y * q11EdgeS001G001082P01AtanValue.lo) = N3.frac (38454965606128127035015625) (343945736467664228080156672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-130363094552815543106025595367981 : Int) * 343945736467664228080156672 + (38454965606128127035015625 : Int) * 220125271339305105971300270080000) * (220125271339305105971300270080000 : Int) = (-105751916564893541803615595367981 : Int) * 220125271339305105971300270080000 * 343945736467664228080156672 := rfl
  have hBridge57 : ((q11EdgeS001G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P01AtanValue.lo)) = N3.frac (-105751916564893541803615595367981) (220125271339305105971300270080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1557114846711 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-641908408841 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P01LogValue.hi) - (1 : Rat)) = N3.frac (-641908408841) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (100101384004713102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (203086753120724678567 : Int) * (-641908408841 : Int) * (220125271339305105971300270080000 : Int) = (-130363094552409369599784146010847 : Int) * 100101384004713102500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P01LogValue.hi) - (1 : Rat))) = N3.frac (-130363094552409369599784146010847) (220125271339305105971300270080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2916622318000000 : Int) * (1687649294601 : Int) * (343945736467664228080156672 : Int) = (38454965606173699258734375 : Int) * 40040553601885241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G001082Y * q11EdgeS001G001082P01AtanValue.hi) = N3.frac (38454965606173699258734375) (343945736467664228080156672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-130363094552409369599784146010847 : Int) * 343945736467664228080156672 + (38454965606173699258734375 : Int) * 220125271339305105971300270080000) * (220125271339305105971300270080000 : Int) = (-105751916564458202074194146010847 : Int) * 220125271339305105971300270080000 * 343945736467664228080156672 := rfl
  have hBridge77 : ((q11EdgeS001G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P01AtanValue.hi)) = N3.frac (-105751916564458202074194146010847) (220125271339305105971300270080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220125271339305105971300270080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-528224048131 : Int) * 220125271339305105971300270080000 ≤ (-105751916564893541803615595367981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84698644034883182163064199839744 rfl
  have hInt80 : (-105751916564893541803615595367981 : Int) * 1099511627776 < ((-528224048131 : Int)+1) * 220125271339305105971300270080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135426627304421923808236070240255 rfl
  have hBridge81 : (rdn ((q11EdgeS001G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P01AtanValue.lo))) = N3.frac (-528224048131) 1099511627776 := root129_rdn_cert (-528224048131 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220125271339305105971300270080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-528224048128 : Int)-1) * 220125271339305105971300270080000 < (-105751916564458202074194146010847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123109195888014151612016757833727 rfl
  have hInt84 : (-105751916564458202074194146010847 : Int) * 1099511627776 ≤ (-528224048128 : Int) * 220125271339305105971300270080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97016075451290954359283512246272 rfl
  have hBridge85 : (rup ((q11EdgeS001G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P01AtanValue.hi))) = N3.frac (-528224048128) 1099511627776 := root129_rup_cert (-528224048128 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G001082P01.g.lo = N3.frac (-528224048131) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-528224048131 : Int) * 1099511627776 = (-528224048131 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P01AtanValue.lo))) = q11EdgeS001G001082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G001082P01.g.hi = N3.frac (-515843797) (1073741824) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-528224048128 : Int) * 1073741824 = (-515843797 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P01AtanValue.hi))) = q11EdgeS001G001082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G001082P01.l.lo = N3.frac (1557114846709) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1557114846709 : Int) * 2199023255552 = (1557114846709 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P01LogValue.lo) = q11EdgeS001G001082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G001082P01.l.hi = N3.frac (1557114846711) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1557114846711 : Int) * 2199023255552 = (1557114846711 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P01LogValue.hi) = q11EdgeS001G001082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G001082P01.a.lo = N3.frac (1687649294599) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1687649294599 : Int) * 1099511627776 = (1687649294599 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G001082P01AtanValue.lo = q11EdgeS001G001082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G001082P01.a.hi = N3.frac (1687649294601) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1687649294601 : Int) * 1099511627776 = (1687649294601 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G001082P01AtanValue.hi = q11EdgeS001G001082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G001082P01_exact : edge (q11EdgeS001G001082X - pinnedEdge 1) q11EdgeS001G001082Y = q11EdgeS001G001082P01 := by
  rw [q11EdgeS001G001082P01U_exact]
  exact q11EdgeS001G001082P01AtU_exact

end Li2Lean.P0.Q11Data
end
