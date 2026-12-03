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
def q11EdgeS001G001082P02U : Rat := ((381148160240271081509 : Rat) / 200202768009426205000)
def q11EdgeS001G001082P02LogArgument : Rat := ((145486587198189753622560939489504521717081 : Rat) / 40081148318636128665559733340702025000000)
def q11EdgeS001G001082P02AtanArgument : Rat := ((381148160240271081509 : Rat) / 14583111590000000000)
theorem q11EdgeS001G001082P02U_exact : q11EdgeS001G001082X - pinnedEdge 2 = q11EdgeS001G001082P02U := by
  have hBridge1 : q11EdgeS001G001082X = N3.frac (481249544244984184009) (200202768009426205000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481249544244984184009 : Int) * 32 - (16 : Int) * 200202768009426205000) * (200202768009426205000 : Int) = (381148160240271081509 : Int) * 200202768009426205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G001082X - pinnedEdge 2) = N3.frac (381148160240271081509) (200202768009426205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G001082P02U = N3.frac (381148160240271081509) (200202768009426205000) := rfl
  have hInt9 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (381148160240271081509 : Int) * 200202768009426205000 = (381148160240271081509 : Int) * 200202768009426205000 := rfl
  have hBridge12 : (q11EdgeS001G001082X - pinnedEdge 2) = q11EdgeS001G001082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G001082P02LogArgument_exact : q11EdgeS001G001082P02U ^ 2 + q11EdgeS001G001082Y ^ 2 = q11EdgeS001G001082P02LogArgument := by
  have hBridge1 : q11EdgeS001G001082P02U = N3.frac (381148160240271081509) (200202768009426205000) := rfl
  have hInt2 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (381148160240271081509 : Int) * (381148160240271081509 : Int) * (40081148318636128665559733340702025000000 : Int) = (145273920054543361294460939489504521717081 : Int) * 200202768009426205000 * 200202768009426205000 := rfl
  have hBridge6 : (q11EdgeS001G001082P02U * q11EdgeS001G001082P02U) = N3.frac (145273920054543361294460939489504521717081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P02U ^ 2) = (q11EdgeS001G001082P02U * q11EdgeS001G001082P02U) := pow_two q11EdgeS001G001082P02U
  have hBridge8 : (q11EdgeS001G001082P02U ^ 2) = N3.frac (145273920054543361294460939489504521717081) (40081148318636128665559733340702025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt10 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1603245932745445146622389333628081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2916622318000000 : Int) * (2916622318000000 : Int) * (1603245932745445146622389333628081 : Int) = (8506685745855693124000000000000 : Int) * 40040553601885241 * 40040553601885241 := rfl
  have hBridge14 : (q11EdgeS001G001082Y * q11EdgeS001G001082Y) = N3.frac (8506685745855693124000000000000) (1603245932745445146622389333628081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G001082Y ^ 2) = (q11EdgeS001G001082Y * q11EdgeS001G001082Y) := pow_two q11EdgeS001G001082Y
  have hBridge16 : (q11EdgeS001G001082Y ^ 2) = N3.frac (8506685745855693124000000000000) (1603245932745445146622389333628081) := hBridge15.trans hBridge14
  have hInt17 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1603245932745445146622389333628081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((145273920054543361294460939489504521717081 : Int) * 1603245932745445146622389333628081 + (8506685745855693124000000000000 : Int) * 40081148318636128665559733340702025000000) * (40081148318636128665559733340702025000000 : Int) = (145486587198189753622560939489504521717081 : Int) * 40081148318636128665559733340702025000000 * 1603245932745445146622389333628081 := rfl
  have hBridge21 : ((q11EdgeS001G001082P02U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = N3.frac (145486587198189753622560939489504521717081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G001082P02LogArgument = N3.frac (145486587198189753622560939489504521717081) (40081148318636128665559733340702025000000) := rfl
  have hInt23 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145486587198189753622560939489504521717081 : Int) * 40081148318636128665559733340702025000000 = (145486587198189753622560939489504521717081 : Int) * 40081148318636128665559733340702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G001082P02U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = q11EdgeS001G001082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G001082P02AtanArgument_exact : q11EdgeS001G001082P02U / q11EdgeS001G001082Y = q11EdgeS001G001082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G001082P02U = N3.frac (381148160240271081509) (200202768009426205000) := rfl
  have hBridge2 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2916622318000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (381148160240271081509 : Int) * 40040553601885241 * (14583111590000000000 : Int) = (381148160240271081509 : Int) * 200202768009426205000 * (2916622318000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G001082P02U / q11EdgeS001G001082Y) = N3.frac (381148160240271081509) (14583111590000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G001082P02AtanArgument = N3.frac (381148160240271081509) (14583111590000000000) := rfl
  have hInt10 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (381148160240271081509 : Int) * 14583111590000000000 = (381148160240271081509 : Int) * 14583111590000000000 := rfl
  have hBridge13 : (q11EdgeS001G001082P02U / q11EdgeS001G001082Y) = q11EdgeS001G001082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G001082P02LogK : Int := 2
def q11EdgeS001G001082P02LogDown : Rat := ((498876033435 : Rat) / 549755813888)
def q11EdgeS001G001082P02LogUp : Rat := ((997752066871 : Rat) / 1099511627776)
def q11EdgeS001G001082P02LogY : Rat := ((-50879780453 : Rat) / 1048631847323)
theorem q11EdgeS001G001082P02LogK_exact : logRed q11EdgeS001G001082P02LogArgument = q11EdgeS001G001082P02LogK := by
  have hBridge1 : q11EdgeS001G001082P02LogArgument = N3.frac (145486587198189753622560939489504521717081) (40081148318636128665559733340702025000000) := rfl
  have hInt2 : (40081148318636128665559733340702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6307368178088379888991644748410105742679 : Int) * 145486587198189753622560939489504521717081 + (22894490525509161833697347756735365189673 : Int) * 40081148318636128665559733340702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G001082P02LogArgument.num = (145486587198189753622560939489504521717081 : Int) ∧ q11EdgeS001G001082P02LogArgument.den = (40081148318636128665559733340702025000000 : Nat) := N3.canonical hInt2 (-6307368178088379888991644748410105742679) (22894490525509161833697347756735365189673) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 145486587198189753622560939489504521717081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145486587198189753622560939489504521717081 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145486587198189753622560939489504521717081 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40081148318636128665559733340702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40081148318636128665559733340702025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40081148318636128665559733340702025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (160324593274544514662238933362808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145486587198189753622560939489504521717081 : Int) * 1 * (160324593274544514662238933362808100000000 : Int) = (145486587198189753622560939489504521717081 : Int) * 40081148318636128665559733340702025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G001082P02LogArgument / pow2z (2 : Int)) = N3.frac (145486587198189753622560939489504521717081) (160324593274544514662238933362808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (160324593274544514662238933362808100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160324593274544514662238933362808099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (145486587198189753622560939489504521717081 : Int) * 3 ≤ (4 : Int) * 160324593274544514662238933362808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204838611503608797781272914982718834848757 rfl
  have hBridge42 : (q11EdgeS001G001082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (160324593274544514662238933362808100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160324593274544514662238933362808099999999 rfl
  have hInt45 : (2 : Int) * 160324593274544514662238933362808100000000 ≤ (145486587198189753622560939489504521717081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115810575045480231543204951742897365151243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G001082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G001082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G001082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145486587198189753622560939489504521717081 : Int) - (Nat.log2 40081148318636128665559733340702025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G001082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G001082P02LogDown_exact : rdn (q11EdgeS001G001082P02LogArgument / pow2z q11EdgeS001G001082P02LogK) = q11EdgeS001G001082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G001082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G001082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P02LogArgument = N3.frac (145486587198189753622560939489504521717081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160324593274544514662238933362808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145486587198189753622560939489504521717081 : Int) * 1 * (160324593274544514662238933362808100000000 : Int) = (145486587198189753622560939489504521717081 : Int) * 40081148318636128665559733340702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P02LogArgument / pow2z q11EdgeS001G001082P02LogK) = N3.frac (145486587198189753622560939489504521717081) (160324593274544514662238933362808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160324593274544514662238933362808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (997752066870 : Int) * 160324593274544514662238933362808100000000 ≤ (145486587198189753622560939489504521717081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87688263996455591334973778682425853241856 rfl
  have hInt18 : (145486587198189753622560939489504521717081 : Int) * 1099511627776 < ((997752066870 : Int)+1) * 160324593274544514662238933362808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72636329278088923327265154680382246758143 rfl
  have hBridge19 : (rdn (q11EdgeS001G001082P02LogArgument / pow2z q11EdgeS001G001082P02LogK)) = N3.frac (997752066870) 1099511627776 := root129_rdn_cert (997752066870 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082P02LogDown = N3.frac (498876033435) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997752066870 : Int) * 549755813888 = (498876033435 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G001082P02LogArgument / pow2z q11EdgeS001G001082P02LogK)) = q11EdgeS001G001082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082P02LogUp_exact : rup (q11EdgeS001G001082P02LogArgument / pow2z q11EdgeS001G001082P02LogK) = q11EdgeS001G001082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G001082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G001082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P02LogArgument = N3.frac (145486587198189753622560939489504521717081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160324593274544514662238933362808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145486587198189753622560939489504521717081 : Int) * 1 * (160324593274544514662238933362808100000000 : Int) = (145486587198189753622560939489504521717081 : Int) * 40081148318636128665559733340702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P02LogArgument / pow2z q11EdgeS001G001082P02LogK) = N3.frac (145486587198189753622560939489504521717081) (160324593274544514662238933362808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160324593274544514662238933362808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((997752066871 : Int)-1) * 160324593274544514662238933362808100000000 < (145486587198189753622560939489504521717081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87688263996455591334973778682425853241855 rfl
  have hInt18 : (145486587198189753622560939489504521717081 : Int) * 1099511627776 ≤ (997752066871 : Int) * 160324593274544514662238933362808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72636329278088923327265154680382246758144 rfl
  have hBridge19 : (rup (q11EdgeS001G001082P02LogArgument / pow2z q11EdgeS001G001082P02LogK)) = N3.frac (997752066871) 1099511627776 := root129_rup_cert (997752066871 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082P02LogUp = N3.frac (997752066871) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997752066871 : Int) * 1099511627776 = (997752066871 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G001082P02LogArgument / pow2z q11EdgeS001G001082P02LogK)) = q11EdgeS001G001082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082P02LogY_exact : logCoordinate q11EdgeS001G001082P02LogDown = q11EdgeS001G001082P02LogY := by
  have hBridge1 : q11EdgeS001G001082P02LogDown = N3.frac (498876033435) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((498876033435 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-50879780453 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G001082P02LogDown - (1 : Rat)) = N3.frac (-50879780453) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((498876033435 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1048631847323 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G001082P02LogDown + (1 : Rat)) = N3.frac (1048631847323) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50879780453 : Int) * 549755813888 * (1048631847323 : Int) = (-50879780453 : Int) * 549755813888 * (1048631847323 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G001082P02LogDown - (1 : Rat)) / (q11EdgeS001G001082P02LogDown + (1 : Rat))) = N3.frac (-50879780453) (1048631847323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G001082P02LogDown = ((q11EdgeS001G001082P02LogDown - (1 : Rat)) / (q11EdgeS001G001082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G001082P02LogDown = N3.frac (-50879780453) (1048631847323) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G001082P02LogY = N3.frac (-50879780453) (1048631847323) := rfl
  have hInt23 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50879780453 : Int) * 1048631847323 = (-50879780453 : Int) * 1048631847323 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G001082P02LogDown = q11EdgeS001G001082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G001082P02LogH0 : Rat := ((5575384531672793247928766228824937997867690518547107550297416298675606904496233920168782499947291822341787984801770208008972 : Rat) / 5571006581263746249566757681027789826044952702400934221856915077194128738650333415777987210944032662811846679818411645078785)
def q11EdgeS001G001082P02LogH1 : Rat := ((1691143187667938033143649840112944254335653451770151863153872540503869994694002356760946135346611843 : Rat) / 5066261295080422738469148900447730582655273727735449561897283157505962392848784029832330871288930665)
def q11EdgeS001G001082P02LogH2 : Rat := ((923001734706017626951221854090643086772497338019024843268966433627312462432 : Rat) / 4607247027198372307046394557611648515610257593844388656277252116621804986385)
def q11EdgeS001G001082P02LogH3 : Rat := ((119928771160533732222608817439688532092306871567359 : Rat) / 837964089623264578921212757522010476499693785415013)
def q11EdgeS001G001082P02LogH4 : Rat := ((12119215031951032732896500 : Rat) / 108863246370784710644366571)
def q11EdgeS001G001082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082P02LogP1 : Rat := ((2588752058945480885209 : Rat) / 1099628751220047582266329)
def q11EdgeS001G001082P02LogP2 : Rat := ((6701637222694466539662855124539594234973681 : Rat) / 1209183390509761297144607153711414829003887136241)
def q11EdgeS001G001082P02LogP3 : Rat := ((17348877158555974453427103317874188249839069760438087058697184329 : Rat) / 1329652821702271950085539554866276627881748223331713897915512876369929289)
def q11EdgeS001G001082P02LogP4 : Rat := ((44911941464604002907758542241527280605586698429689814983677608850399720063658762689761 : Rat) / 1462124471884681887004083376752591798746110743935194678758234677490898237474396545406156095610081)
def q11EdgeS001G001082P02LogP5 : Rat := ((116265880937732528854906495004706037223406684204377526062733502838050226939568893102126289057362892120645049 : Rat) / 1607794107146824314449280716025336169132742482655392271820177511455737009711495935289462398540846367333866285661879262649)
def q11EdgeS001G001082P02LogP6 : Rat := ((300983538662665221955295122732010601567091660199851469480012373792170106426757055985338370972189724848217532307636694152603180241 : Rat) / 1767976626260813800574003612747004552062128727980102944202624474859005048341735431127348540991662785222767386209667636936399896714898006860045521)
theorem q11EdgeS001G001082P02LogH6_exact : hsum (q11EdgeS001G001082P02LogY ^ 2) 6 0 = q11EdgeS001G001082P02LogH6 := by
  have hBridge1 : q11EdgeS001G001082P02LogY = N3.frac (-50879780453) (1048631847323) := rfl
  have hInt2 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50879780453 : Int) * (-50879780453 : Int) * (1099628751220047582266329 : Int) = (2588752058945480885209 : Int) * 1048631847323 * 1048631847323 := rfl
  have hBridge6 : (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) = N3.frac (2588752058945480885209) (1099628751220047582266329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P02LogY ^ 2) = (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) := pow_two q11EdgeS001G001082P02LogY
  have hBridge8 : (q11EdgeS001G001082P02LogY ^ 2) = N3.frac (2588752058945480885209) (1099628751220047582266329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G001082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G001082P02LogH5_exact : hsum (q11EdgeS001G001082P02LogY ^ 2) 5 1 = q11EdgeS001G001082P02LogH5 := by
  have hBridge1 : q11EdgeS001G001082P02LogY = N3.frac (-50879780453) (1048631847323) := rfl
  have hInt2 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50879780453 : Int) * (-50879780453 : Int) * (1099628751220047582266329 : Int) = (2588752058945480885209 : Int) * 1048631847323 * 1048631847323 := rfl
  have hBridge6 : (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) = N3.frac (2588752058945480885209) (1099628751220047582266329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P02LogY ^ 2) = (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) := pow_two q11EdgeS001G001082P02LogY
  have hBridge8 : (q11EdgeS001G001082P02LogY ^ 2) = N3.frac (2588752058945480885209) (1099628751220047582266329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2588752058945480885209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1099628751220047582266329 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G001082P02LogY ^ 2) * q11EdgeS001G001082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082P02LogY ^ 2) * q11EdgeS001G001082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082P02LogY ^ 2) * q11EdgeS001G001082P02LogH6)) = q11EdgeS001G001082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P02LogY ^ 2) 5 0 q11EdgeS001G001082P02LogH6 q11EdgeS001G001082P02LogH5 q11EdgeS001G001082P02LogH6_exact hBridge32
theorem q11EdgeS001G001082P02LogH4_exact : hsum (q11EdgeS001G001082P02LogY ^ 2) 4 2 = q11EdgeS001G001082P02LogH4 := by
  have hBridge1 : q11EdgeS001G001082P02LogY = N3.frac (-50879780453) (1048631847323) := rfl
  have hInt2 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50879780453 : Int) * (-50879780453 : Int) * (1099628751220047582266329 : Int) = (2588752058945480885209 : Int) * 1048631847323 * 1048631847323 := rfl
  have hBridge6 : (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) = N3.frac (2588752058945480885209) (1099628751220047582266329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P02LogY ^ 2) = (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) := pow_two q11EdgeS001G001082P02LogY
  have hBridge8 : (q11EdgeS001G001082P02LogY ^ 2) = N3.frac (2588752058945480885209) (1099628751220047582266329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P02LogH4 = N3.frac (12119215031951032732896500) (108863246370784710644366571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12095916263420523404929619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2588752058945480885209 : Int) * (1 : Int) * (12095916263420523404929619 : Int) = (2588752058945480885209 : Int) * 1099628751220047582266329 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G001082P02LogY ^ 2) * q11EdgeS001G001082P02LogH5) = N3.frac (2588752058945480885209) (12095916263420523404929619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12095916263420523404929619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108863246370784710644366571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12095916263420523404929619 + (2588752058945480885209 : Int) * 9) * (108863246370784710644366571 : Int) = (12119215031951032732896500 : Int) * 9 * 12095916263420523404929619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082P02LogY ^ 2) * q11EdgeS001G001082P02LogH5)) = N3.frac (12119215031951032732896500) (108863246370784710644366571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108863246370784710644366571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108863246370784710644366571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12119215031951032732896500 : Int) * 108863246370784710644366571 = (12119215031951032732896500 : Int) * 108863246370784710644366571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082P02LogY ^ 2) * q11EdgeS001G001082P02LogH5)) = q11EdgeS001G001082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P02LogY ^ 2) 4 1 q11EdgeS001G001082P02LogH5 q11EdgeS001G001082P02LogH4 q11EdgeS001G001082P02LogH5_exact hBridge32
theorem q11EdgeS001G001082P02LogH3_exact : hsum (q11EdgeS001G001082P02LogY ^ 2) 3 3 = q11EdgeS001G001082P02LogH3 := by
  have hBridge1 : q11EdgeS001G001082P02LogY = N3.frac (-50879780453) (1048631847323) := rfl
  have hInt2 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50879780453 : Int) * (-50879780453 : Int) * (1099628751220047582266329 : Int) = (2588752058945480885209 : Int) * 1048631847323 * 1048631847323 := rfl
  have hBridge6 : (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) = N3.frac (2588752058945480885209) (1099628751220047582266329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P02LogY ^ 2) = (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) := pow_two q11EdgeS001G001082P02LogY
  have hBridge8 : (q11EdgeS001G001082P02LogY ^ 2) = N3.frac (2588752058945480885209) (1099628751220047582266329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P02LogH3 = N3.frac (119928771160533732222608817439688532092306871567359) (837964089623264578921212757522010476499693785415013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P02LogH4 = N3.frac (12119215031951032732896500) (108863246370784710644366571) := rfl
  have hInt19 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108863246370784710644366571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119709155660466368417316108217430068071384826487859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2588752058945480885209 : Int) * (12119215031951032732896500 : Int) * (119709155660466368417316108217430068071384826487859 : Int) = (31373642866766257898958460322637717274577868500 : Int) * 1099628751220047582266329 * 108863246370784710644366571 := rfl
  have hBridge23 : ((q11EdgeS001G001082P02LogY ^ 2) * q11EdgeS001G001082P02LogH4) = N3.frac (31373642866766257898958460322637717274577868500) (119709155660466368417316108217430068071384826487859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119709155660466368417316108217430068071384826487859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (837964089623264578921212757522010476499693785415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119709155660466368417316108217430068071384826487859 + (31373642866766257898958460322637717274577868500 : Int) * 7) * (837964089623264578921212757522010476499693785415013 : Int) = (119928771160533732222608817439688532092306871567359 : Int) * 7 * 119709155660466368417316108217430068071384826487859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082P02LogY ^ 2) * q11EdgeS001G001082P02LogH4)) = N3.frac (119928771160533732222608817439688532092306871567359) (837964089623264578921212757522010476499693785415013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (837964089623264578921212757522010476499693785415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (837964089623264578921212757522010476499693785415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119928771160533732222608817439688532092306871567359 : Int) * 837964089623264578921212757522010476499693785415013 = (119928771160533732222608817439688532092306871567359 : Int) * 837964089623264578921212757522010476499693785415013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082P02LogY ^ 2) * q11EdgeS001G001082P02LogH4)) = q11EdgeS001G001082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P02LogY ^ 2) 3 2 q11EdgeS001G001082P02LogH4 q11EdgeS001G001082P02LogH3 q11EdgeS001G001082P02LogH4_exact hBridge32
theorem q11EdgeS001G001082P02LogH2_exact : hsum (q11EdgeS001G001082P02LogY ^ 2) 2 4 = q11EdgeS001G001082P02LogH2 := by
  have hBridge1 : q11EdgeS001G001082P02LogY = N3.frac (-50879780453) (1048631847323) := rfl
  have hInt2 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50879780453 : Int) * (-50879780453 : Int) * (1099628751220047582266329 : Int) = (2588752058945480885209 : Int) * 1048631847323 * 1048631847323 := rfl
  have hBridge6 : (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) = N3.frac (2588752058945480885209) (1099628751220047582266329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P02LogY ^ 2) = (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) := pow_two q11EdgeS001G001082P02LogY
  have hBridge8 : (q11EdgeS001G001082P02LogY ^ 2) = N3.frac (2588752058945480885209) (1099628751220047582266329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P02LogH2 = N3.frac (923001734706017626951221854090643086772497338019024843268966433627312462432) (4607247027198372307046394557611648515610257593844388656277252116621804986385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P02LogH3 = N3.frac (119928771160533732222608817439688532092306871567359) (837964089623264578921212757522010476499693785415013) := rfl
  have hInt19 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (837964089623264578921212757522010476499693785415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (921449405439674461409278911522329703122051518768877731255450423324360997277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2588752058945480885209 : Int) * (119928771160533732222608817439688532092306871567359 : Int) * (921449405439674461409278911522329703122051518768877731255450423324360997277 : Int) = (310465853268633108388588513662676730089163850029422402703202060590293031 : Int) * 1099628751220047582266329 * 837964089623264578921212757522010476499693785415013 := rfl
  have hBridge23 : ((q11EdgeS001G001082P02LogY ^ 2) * q11EdgeS001G001082P02LogH3) = N3.frac (310465853268633108388588513662676730089163850029422402703202060590293031) (921449405439674461409278911522329703122051518768877731255450423324360997277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (921449405439674461409278911522329703122051518768877731255450423324360997277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4607247027198372307046394557611648515610257593844388656277252116621804986385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 921449405439674461409278911522329703122051518768877731255450423324360997277 + (310465853268633108388588513662676730089163850029422402703202060590293031 : Int) * 5) * (4607247027198372307046394557611648515610257593844388656277252116621804986385 : Int) = (923001734706017626951221854090643086772497338019024843268966433627312462432 : Int) * 5 * 921449405439674461409278911522329703122051518768877731255450423324360997277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082P02LogY ^ 2) * q11EdgeS001G001082P02LogH3)) = N3.frac (923001734706017626951221854090643086772497338019024843268966433627312462432) (4607247027198372307046394557611648515610257593844388656277252116621804986385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4607247027198372307046394557611648515610257593844388656277252116621804986385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4607247027198372307046394557611648515610257593844388656277252116621804986385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (923001734706017626951221854090643086772497338019024843268966433627312462432 : Int) * 4607247027198372307046394557611648515610257593844388656277252116621804986385 = (923001734706017626951221854090643086772497338019024843268966433627312462432 : Int) * 4607247027198372307046394557611648515610257593844388656277252116621804986385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082P02LogY ^ 2) * q11EdgeS001G001082P02LogH3)) = q11EdgeS001G001082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P02LogY ^ 2) 2 3 q11EdgeS001G001082P02LogH3 q11EdgeS001G001082P02LogH2 q11EdgeS001G001082P02LogH3_exact hBridge32
theorem q11EdgeS001G001082P02LogH1_exact : hsum (q11EdgeS001G001082P02LogY ^ 2) 1 5 = q11EdgeS001G001082P02LogH1 := by
  have hBridge1 : q11EdgeS001G001082P02LogY = N3.frac (-50879780453) (1048631847323) := rfl
  have hInt2 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50879780453 : Int) * (-50879780453 : Int) * (1099628751220047582266329 : Int) = (2588752058945480885209 : Int) * 1048631847323 * 1048631847323 := rfl
  have hBridge6 : (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) = N3.frac (2588752058945480885209) (1099628751220047582266329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P02LogY ^ 2) = (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) := pow_two q11EdgeS001G001082P02LogY
  have hBridge8 : (q11EdgeS001G001082P02LogY ^ 2) = N3.frac (2588752058945480885209) (1099628751220047582266329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P02LogH1 = N3.frac (1691143187667938033143649840112944254335653451770151863153872540503869994694002356760946135346611843) (5066261295080422738469148900447730582655273727735449561897283157505962392848784029832330871288930665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P02LogH2 = N3.frac (923001734706017626951221854090643086772497338019024843268966433627312462432) (4607247027198372307046394557611648515610257593844388656277252116621804986385) := rfl
  have hInt19 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4607247027198372307046394557611648515610257593844388656277252116621804986385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5066261295080422738469148900447730582655273727735449561897283157505962392848784029832330871288930665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2588752058945480885209 : Int) * (923001734706017626951221854090643086772497338019024843268966433627312462432 : Int) * (5066261295080422738469148900447730582655273727735449561897283157505962392848784029832330871288930665 : Int) = (2389422641130453653933539963700726783895542525002009188111488001882530411074346816835844916968288 : Int) * 1099628751220047582266329 * 4607247027198372307046394557611648515610257593844388656277252116621804986385 := rfl
  have hBridge23 : ((q11EdgeS001G001082P02LogY ^ 2) * q11EdgeS001G001082P02LogH2) = N3.frac (2389422641130453653933539963700726783895542525002009188111488001882530411074346816835844916968288) (5066261295080422738469148900447730582655273727735449561897283157505962392848784029832330871288930665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5066261295080422738469148900447730582655273727735449561897283157505962392848784029832330871288930665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5066261295080422738469148900447730582655273727735449561897283157505962392848784029832330871288930665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5066261295080422738469148900447730582655273727735449561897283157505962392848784029832330871288930665 + (2389422641130453653933539963700726783895542525002009188111488001882530411074346816835844916968288 : Int) * 3) * (5066261295080422738469148900447730582655273727735449561897283157505962392848784029832330871288930665 : Int) = (1691143187667938033143649840112944254335653451770151863153872540503869994694002356760946135346611843 : Int) * 3 * 5066261295080422738469148900447730582655273727735449561897283157505962392848784029832330871288930665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082P02LogY ^ 2) * q11EdgeS001G001082P02LogH2)) = N3.frac (1691143187667938033143649840112944254335653451770151863153872540503869994694002356760946135346611843) (5066261295080422738469148900447730582655273727735449561897283157505962392848784029832330871288930665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5066261295080422738469148900447730582655273727735449561897283157505962392848784029832330871288930665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5066261295080422738469148900447730582655273727735449561897283157505962392848784029832330871288930665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1691143187667938033143649840112944254335653451770151863153872540503869994694002356760946135346611843 : Int) * 5066261295080422738469148900447730582655273727735449561897283157505962392848784029832330871288930665 = (1691143187667938033143649840112944254335653451770151863153872540503869994694002356760946135346611843 : Int) * 5066261295080422738469148900447730582655273727735449561897283157505962392848784029832330871288930665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082P02LogY ^ 2) * q11EdgeS001G001082P02LogH2)) = q11EdgeS001G001082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P02LogY ^ 2) 1 4 q11EdgeS001G001082P02LogH2 q11EdgeS001G001082P02LogH1 q11EdgeS001G001082P02LogH2_exact hBridge32
theorem q11EdgeS001G001082P02LogH0_exact : hsum (q11EdgeS001G001082P02LogY ^ 2) 0 6 = q11EdgeS001G001082P02LogH0 := by
  have hBridge1 : q11EdgeS001G001082P02LogY = N3.frac (-50879780453) (1048631847323) := rfl
  have hInt2 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50879780453 : Int) * (-50879780453 : Int) * (1099628751220047582266329 : Int) = (2588752058945480885209 : Int) * 1048631847323 * 1048631847323 := rfl
  have hBridge6 : (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) = N3.frac (2588752058945480885209) (1099628751220047582266329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P02LogY ^ 2) = (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) := pow_two q11EdgeS001G001082P02LogY
  have hBridge8 : (q11EdgeS001G001082P02LogY ^ 2) = N3.frac (2588752058945480885209) (1099628751220047582266329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P02LogH0 = N3.frac (5575384531672793247928766228824937997867690518547107550297416298675606904496233920168782499947291822341787984801770208008972) (5571006581263746249566757681027789826044952702400934221856915077194128738650333415777987210944032662811846679818411645078785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P02LogH1 = N3.frac (1691143187667938033143649840112944254335653451770151863153872540503869994694002356760946135346611843) (5066261295080422738469148900447730582655273727735449561897283157505962392848784029832330871288930665) := rfl
  have hInt19 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5066261295080422738469148900447730582655273727735449561897283157505962392848784029832330871288930665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5571006581263746249566757681027789826044952702400934221856915077194128738650333415777987210944032662811846679818411645078785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2588752058945480885209 : Int) * (1691143187667938033143649840112944254335653451770151863153872540503869994694002356760946135346611843 : Int) * (5571006581263746249566757681027789826044952702400934221856915077194128738650333415777987210944032662811846679818411645078785 : Int) = (4377950409046998362008547797148171822737816146173328440501221481478165845900504390795289003259159529941304983358562930187 : Int) * 1099628751220047582266329 * 5066261295080422738469148900447730582655273727735449561897283157505962392848784029832330871288930665 := rfl
  have hBridge23 : ((q11EdgeS001G001082P02LogY ^ 2) * q11EdgeS001G001082P02LogH1) = N3.frac (4377950409046998362008547797148171822737816146173328440501221481478165845900504390795289003259159529941304983358562930187) (5571006581263746249566757681027789826044952702400934221856915077194128738650333415777987210944032662811846679818411645078785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5571006581263746249566757681027789826044952702400934221856915077194128738650333415777987210944032662811846679818411645078785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5571006581263746249566757681027789826044952702400934221856915077194128738650333415777987210944032662811846679818411645078785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5571006581263746249566757681027789826044952702400934221856915077194128738650333415777987210944032662811846679818411645078785 + (4377950409046998362008547797148171822737816146173328440501221481478165845900504390795289003259159529941304983358562930187 : Int) * 1) * (5571006581263746249566757681027789826044952702400934221856915077194128738650333415777987210944032662811846679818411645078785 : Int) = (5575384531672793247928766228824937997867690518547107550297416298675606904496233920168782499947291822341787984801770208008972 : Int) * 1 * 5571006581263746249566757681027789826044952702400934221856915077194128738650333415777987210944032662811846679818411645078785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082P02LogY ^ 2) * q11EdgeS001G001082P02LogH1)) = N3.frac (5575384531672793247928766228824937997867690518547107550297416298675606904496233920168782499947291822341787984801770208008972) (5571006581263746249566757681027789826044952702400934221856915077194128738650333415777987210944032662811846679818411645078785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5571006581263746249566757681027789826044952702400934221856915077194128738650333415777987210944032662811846679818411645078785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5571006581263746249566757681027789826044952702400934221856915077194128738650333415777987210944032662811846679818411645078785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5575384531672793247928766228824937997867690518547107550297416298675606904496233920168782499947291822341787984801770208008972 : Int) * 5571006581263746249566757681027789826044952702400934221856915077194128738650333415777987210944032662811846679818411645078785 = (5575384531672793247928766228824937997867690518547107550297416298675606904496233920168782499947291822341787984801770208008972 : Int) * 5571006581263746249566757681027789826044952702400934221856915077194128738650333415777987210944032662811846679818411645078785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082P02LogY ^ 2) * q11EdgeS001G001082P02LogH1)) = q11EdgeS001G001082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P02LogY ^ 2) 0 5 q11EdgeS001G001082P02LogH1 q11EdgeS001G001082P02LogH0 q11EdgeS001G001082P02LogH1_exact hBridge32
theorem q11EdgeS001G001082P02LogP0_exact : (q11EdgeS001G001082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G001082P02LogP0 := by
  have hBridge1 : q11EdgeS001G001082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G001082P02LogP1_exact : (q11EdgeS001G001082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G001082P02LogP1 := by
  have hBridge1 : q11EdgeS001G001082P02LogP1 = N3.frac (2588752058945480885209) (1099628751220047582266329) := rfl
  have hBridge2 : q11EdgeS001G001082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082P02LogY = N3.frac (-50879780453) (1048631847323) := rfl
  have hInt4 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50879780453 : Int) * (-50879780453 : Int) * (1099628751220047582266329 : Int) = (2588752058945480885209 : Int) * 1048631847323 * 1048631847323 := rfl
  have hBridge8 : (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) = N3.frac (2588752058945480885209) (1099628751220047582266329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P02LogY ^ 2) = (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) := pow_two q11EdgeS001G001082P02LogY
  have hBridge10 : (q11EdgeS001G001082P02LogY ^ 2) = N3.frac (2588752058945480885209) (1099628751220047582266329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2588752058945480885209 : Int) * (1099628751220047582266329 : Int) = (2588752058945480885209 : Int) * 1 * 1099628751220047582266329 := rfl
  have hBridge15 : (q11EdgeS001G001082P02LogP0 * (q11EdgeS001G001082P02LogY ^ 2)) = N3.frac (2588752058945480885209) (1099628751220047582266329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2588752058945480885209 : Int) * 1099628751220047582266329 = (2588752058945480885209 : Int) * 1099628751220047582266329 := rfl
  have hBridge19 : (q11EdgeS001G001082P02LogP0 * (q11EdgeS001G001082P02LogY ^ 2)) = q11EdgeS001G001082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P02LogY ^ 2) 0 q11EdgeS001G001082P02LogP0 q11EdgeS001G001082P02LogP1 q11EdgeS001G001082P02LogP0_exact hBridge19
theorem q11EdgeS001G001082P02LogP2_exact : (q11EdgeS001G001082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G001082P02LogP2 := by
  have hBridge1 : q11EdgeS001G001082P02LogP2 = N3.frac (6701637222694466539662855124539594234973681) (1209183390509761297144607153711414829003887136241) := rfl
  have hBridge2 : q11EdgeS001G001082P02LogP1 = N3.frac (2588752058945480885209) (1099628751220047582266329) := rfl
  have hBridge3 : q11EdgeS001G001082P02LogY = N3.frac (-50879780453) (1048631847323) := rfl
  have hInt4 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50879780453 : Int) * (-50879780453 : Int) * (1099628751220047582266329 : Int) = (2588752058945480885209 : Int) * 1048631847323 * 1048631847323 := rfl
  have hBridge8 : (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) = N3.frac (2588752058945480885209) (1099628751220047582266329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P02LogY ^ 2) = (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) := pow_two q11EdgeS001G001082P02LogY
  have hBridge10 : (q11EdgeS001G001082P02LogY ^ 2) = N3.frac (2588752058945480885209) (1099628751220047582266329) := hBridge9.trans hBridge8
  have hInt11 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1209183390509761297144607153711414829003887136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2588752058945480885209 : Int) * (2588752058945480885209 : Int) * (1209183390509761297144607153711414829003887136241 : Int) = (6701637222694466539662855124539594234973681 : Int) * 1099628751220047582266329 * 1099628751220047582266329 := rfl
  have hBridge15 : (q11EdgeS001G001082P02LogP1 * (q11EdgeS001G001082P02LogY ^ 2)) = N3.frac (6701637222694466539662855124539594234973681) (1209183390509761297144607153711414829003887136241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1209183390509761297144607153711414829003887136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1209183390509761297144607153711414829003887136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6701637222694466539662855124539594234973681 : Int) * 1209183390509761297144607153711414829003887136241 = (6701637222694466539662855124539594234973681 : Int) * 1209183390509761297144607153711414829003887136241 := rfl
  have hBridge19 : (q11EdgeS001G001082P02LogP1 * (q11EdgeS001G001082P02LogY ^ 2)) = q11EdgeS001G001082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P02LogY ^ 2) 1 q11EdgeS001G001082P02LogP1 q11EdgeS001G001082P02LogP2 q11EdgeS001G001082P02LogP1_exact hBridge19
theorem q11EdgeS001G001082P02LogP3_exact : (q11EdgeS001G001082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G001082P02LogP3 := by
  have hBridge1 : q11EdgeS001G001082P02LogP3 = N3.frac (17348877158555974453427103317874188249839069760438087058697184329) (1329652821702271950085539554866276627881748223331713897915512876369929289) := rfl
  have hBridge2 : q11EdgeS001G001082P02LogP2 = N3.frac (6701637222694466539662855124539594234973681) (1209183390509761297144607153711414829003887136241) := rfl
  have hBridge3 : q11EdgeS001G001082P02LogY = N3.frac (-50879780453) (1048631847323) := rfl
  have hInt4 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50879780453 : Int) * (-50879780453 : Int) * (1099628751220047582266329 : Int) = (2588752058945480885209 : Int) * 1048631847323 * 1048631847323 := rfl
  have hBridge8 : (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) = N3.frac (2588752058945480885209) (1099628751220047582266329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P02LogY ^ 2) = (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) := pow_two q11EdgeS001G001082P02LogY
  have hBridge10 : (q11EdgeS001G001082P02LogY ^ 2) = N3.frac (2588752058945480885209) (1099628751220047582266329) := hBridge9.trans hBridge8
  have hInt11 : (1209183390509761297144607153711414829003887136241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1329652821702271950085539554866276627881748223331713897915512876369929289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6701637222694466539662855124539594234973681 : Int) * (2588752058945480885209 : Int) * (1329652821702271950085539554866276627881748223331713897915512876369929289 : Int) = (17348877158555974453427103317874188249839069760438087058697184329 : Int) * 1209183390509761297144607153711414829003887136241 * 1099628751220047582266329 := rfl
  have hBridge15 : (q11EdgeS001G001082P02LogP2 * (q11EdgeS001G001082P02LogY ^ 2)) = N3.frac (17348877158555974453427103317874188249839069760438087058697184329) (1329652821702271950085539554866276627881748223331713897915512876369929289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1329652821702271950085539554866276627881748223331713897915512876369929289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1329652821702271950085539554866276627881748223331713897915512876369929289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17348877158555974453427103317874188249839069760438087058697184329 : Int) * 1329652821702271950085539554866276627881748223331713897915512876369929289 = (17348877158555974453427103317874188249839069760438087058697184329 : Int) * 1329652821702271950085539554866276627881748223331713897915512876369929289 := rfl
  have hBridge19 : (q11EdgeS001G001082P02LogP2 * (q11EdgeS001G001082P02LogY ^ 2)) = q11EdgeS001G001082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P02LogY ^ 2) 2 q11EdgeS001G001082P02LogP2 q11EdgeS001G001082P02LogP3 q11EdgeS001G001082P02LogP2_exact hBridge19
theorem q11EdgeS001G001082P02LogP4_exact : (q11EdgeS001G001082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G001082P02LogP4 := by
  have hBridge1 : q11EdgeS001G001082P02LogP4 = N3.frac (44911941464604002907758542241527280605586698429689814983677608850399720063658762689761) (1462124471884681887004083376752591798746110743935194678758234677490898237474396545406156095610081) := rfl
  have hBridge2 : q11EdgeS001G001082P02LogP3 = N3.frac (17348877158555974453427103317874188249839069760438087058697184329) (1329652821702271950085539554866276627881748223331713897915512876369929289) := rfl
  have hBridge3 : q11EdgeS001G001082P02LogY = N3.frac (-50879780453) (1048631847323) := rfl
  have hInt4 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50879780453 : Int) * (-50879780453 : Int) * (1099628751220047582266329 : Int) = (2588752058945480885209 : Int) * 1048631847323 * 1048631847323 := rfl
  have hBridge8 : (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) = N3.frac (2588752058945480885209) (1099628751220047582266329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P02LogY ^ 2) = (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) := pow_two q11EdgeS001G001082P02LogY
  have hBridge10 : (q11EdgeS001G001082P02LogY ^ 2) = N3.frac (2588752058945480885209) (1099628751220047582266329) := hBridge9.trans hBridge8
  have hInt11 : (1329652821702271950085539554866276627881748223331713897915512876369929289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1462124471884681887004083376752591798746110743935194678758234677490898237474396545406156095610081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17348877158555974453427103317874188249839069760438087058697184329 : Int) * (2588752058945480885209 : Int) * (1462124471884681887004083376752591798746110743935194678758234677490898237474396545406156095610081 : Int) = (44911941464604002907758542241527280605586698429689814983677608850399720063658762689761 : Int) * 1329652821702271950085539554866276627881748223331713897915512876369929289 * 1099628751220047582266329 := rfl
  have hBridge15 : (q11EdgeS001G001082P02LogP3 * (q11EdgeS001G001082P02LogY ^ 2)) = N3.frac (44911941464604002907758542241527280605586698429689814983677608850399720063658762689761) (1462124471884681887004083376752591798746110743935194678758234677490898237474396545406156095610081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1462124471884681887004083376752591798746110743935194678758234677490898237474396545406156095610081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1462124471884681887004083376752591798746110743935194678758234677490898237474396545406156095610081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44911941464604002907758542241527280605586698429689814983677608850399720063658762689761 : Int) * 1462124471884681887004083376752591798746110743935194678758234677490898237474396545406156095610081 = (44911941464604002907758542241527280605586698429689814983677608850399720063658762689761 : Int) * 1462124471884681887004083376752591798746110743935194678758234677490898237474396545406156095610081 := rfl
  have hBridge19 : (q11EdgeS001G001082P02LogP3 * (q11EdgeS001G001082P02LogY ^ 2)) = q11EdgeS001G001082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P02LogY ^ 2) 3 q11EdgeS001G001082P02LogP3 q11EdgeS001G001082P02LogP4 q11EdgeS001G001082P02LogP3_exact hBridge19
theorem q11EdgeS001G001082P02LogP5_exact : (q11EdgeS001G001082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G001082P02LogP5 := by
  have hBridge1 : q11EdgeS001G001082P02LogP5 = N3.frac (116265880937732528854906495004706037223406684204377526062733502838050226939568893102126289057362892120645049) (1607794107146824314449280716025336169132742482655392271820177511455737009711495935289462398540846367333866285661879262649) := rfl
  have hBridge2 : q11EdgeS001G001082P02LogP4 = N3.frac (44911941464604002907758542241527280605586698429689814983677608850399720063658762689761) (1462124471884681887004083376752591798746110743935194678758234677490898237474396545406156095610081) := rfl
  have hBridge3 : q11EdgeS001G001082P02LogY = N3.frac (-50879780453) (1048631847323) := rfl
  have hInt4 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50879780453 : Int) * (-50879780453 : Int) * (1099628751220047582266329 : Int) = (2588752058945480885209 : Int) * 1048631847323 * 1048631847323 := rfl
  have hBridge8 : (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) = N3.frac (2588752058945480885209) (1099628751220047582266329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P02LogY ^ 2) = (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) := pow_two q11EdgeS001G001082P02LogY
  have hBridge10 : (q11EdgeS001G001082P02LogY ^ 2) = N3.frac (2588752058945480885209) (1099628751220047582266329) := hBridge9.trans hBridge8
  have hInt11 : (1462124471884681887004083376752591798746110743935194678758234677490898237474396545406156095610081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1607794107146824314449280716025336169132742482655392271820177511455737009711495935289462398540846367333866285661879262649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44911941464604002907758542241527280605586698429689814983677608850399720063658762689761 : Int) * (2588752058945480885209 : Int) * (1607794107146824314449280716025336169132742482655392271820177511455737009711495935289462398540846367333866285661879262649 : Int) = (116265880937732528854906495004706037223406684204377526062733502838050226939568893102126289057362892120645049 : Int) * 1462124471884681887004083376752591798746110743935194678758234677490898237474396545406156095610081 * 1099628751220047582266329 := rfl
  have hBridge15 : (q11EdgeS001G001082P02LogP4 * (q11EdgeS001G001082P02LogY ^ 2)) = N3.frac (116265880937732528854906495004706037223406684204377526062733502838050226939568893102126289057362892120645049) (1607794107146824314449280716025336169132742482655392271820177511455737009711495935289462398540846367333866285661879262649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1607794107146824314449280716025336169132742482655392271820177511455737009711495935289462398540846367333866285661879262649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1607794107146824314449280716025336169132742482655392271820177511455737009711495935289462398540846367333866285661879262649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116265880937732528854906495004706037223406684204377526062733502838050226939568893102126289057362892120645049 : Int) * 1607794107146824314449280716025336169132742482655392271820177511455737009711495935289462398540846367333866285661879262649 = (116265880937732528854906495004706037223406684204377526062733502838050226939568893102126289057362892120645049 : Int) * 1607794107146824314449280716025336169132742482655392271820177511455737009711495935289462398540846367333866285661879262649 := rfl
  have hBridge19 : (q11EdgeS001G001082P02LogP4 * (q11EdgeS001G001082P02LogY ^ 2)) = q11EdgeS001G001082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P02LogY ^ 2) 4 q11EdgeS001G001082P02LogP4 q11EdgeS001G001082P02LogP5 q11EdgeS001G001082P02LogP4_exact hBridge19
theorem q11EdgeS001G001082P02LogP6_exact : (q11EdgeS001G001082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G001082P02LogP6 := by
  have hBridge1 : q11EdgeS001G001082P02LogP6 = N3.frac (300983538662665221955295122732010601567091660199851469480012373792170106426757055985338370972189724848217532307636694152603180241) (1767976626260813800574003612747004552062128727980102944202624474859005048341735431127348540991662785222767386209667636936399896714898006860045521) := rfl
  have hBridge2 : q11EdgeS001G001082P02LogP5 = N3.frac (116265880937732528854906495004706037223406684204377526062733502838050226939568893102126289057362892120645049) (1607794107146824314449280716025336169132742482655392271820177511455737009711495935289462398540846367333866285661879262649) := rfl
  have hBridge3 : q11EdgeS001G001082P02LogY = N3.frac (-50879780453) (1048631847323) := rfl
  have hInt4 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50879780453 : Int) * (-50879780453 : Int) * (1099628751220047582266329 : Int) = (2588752058945480885209 : Int) * 1048631847323 * 1048631847323 := rfl
  have hBridge8 : (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) = N3.frac (2588752058945480885209) (1099628751220047582266329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P02LogY ^ 2) = (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) := pow_two q11EdgeS001G001082P02LogY
  have hBridge10 : (q11EdgeS001G001082P02LogY ^ 2) = N3.frac (2588752058945480885209) (1099628751220047582266329) := hBridge9.trans hBridge8
  have hInt11 : (1607794107146824314449280716025336169132742482655392271820177511455737009711495935289462398540846367333866285661879262649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1767976626260813800574003612747004552062128727980102944202624474859005048341735431127348540991662785222767386209667636936399896714898006860045521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116265880937732528854906495004706037223406684204377526062733502838050226939568893102126289057362892120645049 : Int) * (2588752058945480885209 : Int) * (1767976626260813800574003612747004552062128727980102944202624474859005048341735431127348540991662785222767386209667636936399896714898006860045521 : Int) = (300983538662665221955295122732010601567091660199851469480012373792170106426757055985338370972189724848217532307636694152603180241 : Int) * 1607794107146824314449280716025336169132742482655392271820177511455737009711495935289462398540846367333866285661879262649 * 1099628751220047582266329 := rfl
  have hBridge15 : (q11EdgeS001G001082P02LogP5 * (q11EdgeS001G001082P02LogY ^ 2)) = N3.frac (300983538662665221955295122732010601567091660199851469480012373792170106426757055985338370972189724848217532307636694152603180241) (1767976626260813800574003612747004552062128727980102944202624474859005048341735431127348540991662785222767386209667636936399896714898006860045521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1767976626260813800574003612747004552062128727980102944202624474859005048341735431127348540991662785222767386209667636936399896714898006860045521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1767976626260813800574003612747004552062128727980102944202624474859005048341735431127348540991662785222767386209667636936399896714898006860045521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (300983538662665221955295122732010601567091660199851469480012373792170106426757055985338370972189724848217532307636694152603180241 : Int) * 1767976626260813800574003612747004552062128727980102944202624474859005048341735431127348540991662785222767386209667636936399896714898006860045521 = (300983538662665221955295122732010601567091660199851469480012373792170106426757055985338370972189724848217532307636694152603180241 : Int) * 1767976626260813800574003612747004552062128727980102944202624474859005048341735431127348540991662785222767386209667636936399896714898006860045521 := rfl
  have hBridge19 : (q11EdgeS001G001082P02LogP5 * (q11EdgeS001G001082P02LogY ^ 2)) = q11EdgeS001G001082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P02LogY ^ 2) 5 q11EdgeS001G001082P02LogP5 q11EdgeS001G001082P02LogP6 q11EdgeS001G001082P02LogP5_exact hBridge19
def q11EdgeS001G001082P02LogPositive : QI := ⟨((1417465971613 : Rat) / 1099511627776), ((1417465971615 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G001082P02LogPositive_exact : logPos q11EdgeS001G001082P02LogArgument q11EdgeS001G001082P02LogK = q11EdgeS001G001082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G001082P02LogArgument q11EdgeS001G001082P02LogK q11EdgeS001G001082P02LogDown q11EdgeS001G001082P02LogUp q11EdgeS001G001082P02LogY q11EdgeS001G001082P02LogH0 q11EdgeS001G001082P02LogP6 q11EdgeS001G001082P02LogPositive
    q11EdgeS001G001082P02LogDown_exact q11EdgeS001G001082P02LogUp_exact q11EdgeS001G001082P02LogY_exact q11EdgeS001G001082P02LogH0_exact q11EdgeS001G001082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P02LogDown = N3.frac (498876033435) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G001082P02LogUp = N3.frac (997752066871) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G001082P02LogY = N3.frac (-50879780453) (1048631847323) := rfl
  have hBridge7 : q11EdgeS001G001082P02LogH0 = N3.frac (5575384531672793247928766228824937997867690518547107550297416298675606904496233920168782499947291822341787984801770208008972) (5571006581263746249566757681027789826044952702400934221856915077194128738650333415777987210944032662811846679818411645078785) := rfl
  have hBridge8 : q11EdgeS001G001082P02LogP6 = N3.frac (300983538662665221955295122732010601567091660199851469480012373792170106426757055985338370972189724848217532307636694152603180241) (1767976626260813800574003612747004552062128727980102944202624474859005048341735431127348540991662785222767386209667636936399896714898006860045521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (498876033435 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498876033434 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G001082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1048631847323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048631847322 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50879780453 : Int) * 1 < (0 : Int) * 1048631847323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50879780452 rfl
  have hBridge16 : q11EdgeS001G001082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G001082P02LogY) = N3.frac (50879780453) (1048631847323) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50879780453) (1048631847323))
  have hInt18 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5571006581263746249566757681027789826044952702400934221856915077194128738650333415777987210944032662811846679818411645078785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5841934922759192949570702095467670834585303571158852710466826380780010366700382999537147364250909453967637547427025105566621736426342555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50879780453 : Int) * (5575384531672793247928766228824937997867690518547107550297416298675606904496233920168782499947291822341787984801770208008972 : Int) * (5841934922759192949570702095467670834585303571158852710466826380780010366700382999537147364250909453967637547427025105566621736426342555 : Int) = (-283674340912563945287876422705773605502845475725826556697311196129758753967299320423519182301626691992672452994187368909252637614224316 : Int) * 1048631847323 * 5571006581263746249566757681027789826044952702400934221856915077194128738650333415777987210944032662811846679818411645078785 := rfl
  have hBridge22 : (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogH0) = N3.frac (-283674340912563945287876422705773605502845475725826556697311196129758753967299320423519182301626691992672452994187368909252637614224316) (5841934922759192949570702095467670834585303571158852710466826380780010366700382999537147364250909453967637547427025105566621736426342555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5841934922759192949570702095467670834585303571158852710466826380780010366700382999537147364250909453967637547427025105566621736426342555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5841934922759192949570702095467670834585303571158852710466826380780010366700382999537147364250909453967637547427025105566621736426342555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-283674340912563945287876422705773605502845475725826556697311196129758753967299320423519182301626691992672452994187368909252637614224316 : Int) * (5841934922759192949570702095467670834585303571158852710466826380780010366700382999537147364250909453967637547427025105566621736426342555 : Int) = (-567348681825127890575752845411547211005690951451653113394622392259517507934598640847038364603253383985344905988374737818505275228448632 : Int) * 1 * 5841934922759192949570702095467670834585303571158852710466826380780010366700382999537147364250909453967637547427025105566621736426342555 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogH0)) = N3.frac (-567348681825127890575752845411547211005690951451653113394622392259517507934598640847038364603253383985344905988374737818505275228448632) (5841934922759192949570702095467670834585303571158852710466826380780010366700382999537147364250909453967637547427025105566621736426342555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1767976626260813800574003612747004552062128727980102944202624474859005048341735431127348540991662785222767386209667636936399896714898006860045521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1853956595619762329701249926204967294063600177089603508766909296296251233804376942942793337006976136809621950279359969122465091953209895989180261406101990283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50879780453 : Int) * (300983538662665221955295122732010601567091660199851469480012373792170106426757055985338370972189724848217532307636694152603180241 : Int) * (1853956595619762329701249926204967294063600177089603508766909296296251233804376942942793337006976136809621950279359969122465091953209895989180261406101990283 : Int) = (15313976367123443720923931225426388963002081420695720870352459650268986065423043333302645901981681368939786792197989453771158689091667629173 : Int) * 1048631847323 * 1767976626260813800574003612747004552062128727980102944202624474859005048341735431127348540991662785222767386209667636936399896714898006860045521 := rfl
  have hBridge32 : ((-q11EdgeS001G001082P02LogY) * q11EdgeS001G001082P02LogP6) = N3.frac (15313976367123443720923931225426388963002081420695720870352459650268986065423043333302645901981681368939786792197989453771158689091667629173) (1853956595619762329701249926204967294063600177089603508766909296296251233804376942942793337006976136809621950279359969122465091953209895989180261406101990283) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1048631847323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50879780453 : Int) * (-50879780453 : Int) * (1099628751220047582266329 : Int) = (2588752058945480885209 : Int) * 1048631847323 * 1048631847323 := rfl
  have hBridge37 : (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) = N3.frac (2588752058945480885209) (1099628751220047582266329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G001082P02LogY ^ 2) = (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogY) := pow_two q11EdgeS001G001082P02LogY
  have hBridge39 : (q11EdgeS001G001082P02LogY ^ 2) = N3.frac (2588752058945480885209) (1099628751220047582266329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1099628751220047582266329 - (2588752058945480885209 : Int) * 1) * (1099628751220047582266329 : Int) = (1097039999161102101381120 : Int) * 1 * 1099628751220047582266329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G001082P02LogY ^ 2)) = N3.frac (1097039999161102101381120) (1099628751220047582266329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1853956595619762329701249926204967294063600177089603508766909296296251233804376942942793337006976136809621950279359969122465091953209895989180261406101990283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1099628751220047582266329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1849592000797390505866120351008185364926730426196698061715820945382363220105044836430573978247514222176271009731590730267506064913261317620479174182688522240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1097039999161102101381120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15313976367123443720923931225426388963002081420695720870352459650268986065423043333302645901981681368939786792197989453771158689091667629173 : Int) * 1099628751220047582266329 * (1849592000797390505866120351008185364926730426196698061715820945382363220105044836430573978247514222176271009731590730267506064913261317620479174182688522240 : Int) = (15313976367123443720923931225426388963002081420695720870352459650268986065423043333302645901981681368939786792197989453771158689091667629173 : Int) * 1853956595619762329701249926204967294063600177089603508766909296296251233804376942942793337006976136809621950279359969122465091953209895989180261406101990283 * (1097039999161102101381120 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G001082P02LogY) * q11EdgeS001G001082P02LogP6) / ((1 : Rat) - (q11EdgeS001G001082P02LogY ^ 2))) = N3.frac (15313976367123443720923931225426388963002081420695720870352459650268986065423043333302645901981681368939786792197989453771158689091667629173) (1849592000797390505866120351008185364926730426196698061715820945382363220105044836430573978247514222176271009731590730267506064913261317620479174182688522240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1849592000797390505866120351008185364926730426196698061715820945382363220105044836430573978247514222176271009731590730267506064913261317620479174182688522240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (924796000398695252933060175504092682463365213098349030857910472691181610052522418215286989123757111088135504865795365133753032456630658810239587091344261120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15313976367123443720923931225426388963002081420695720870352459650268986065423043333302645901981681368939786792197989453771158689091667629173 : Int) * (924796000398695252933060175504092682463365213098349030857910472691181610052522418215286989123757111088135504865795365133753032456630658810239587091344261120 : Int) = (15313976367123443720923931225426388963002081420695720870352459650268986065423043333302645901981681368939786792197989453771158689091667629173 : Int) * 1 * 1849592000797390505866120351008185364926730426196698061715820945382363220105044836430573978247514222176271009731590730267506064913261317620479174182688522240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G001082P02LogY) * q11EdgeS001G001082P02LogP6) / ((1 : Rat) - (q11EdgeS001G001082P02LogY ^ 2)))) = N3.frac (15313976367123443720923931225426388963002081420695720870352459650268986065423043333302645901981681368939786792197989453771158689091667629173) (924796000398695252933060175504092682463365213098349030857910472691181610052522418215286989123757111088135504865795365133753032456630658810239587091344261120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G001082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G001082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G001082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G001082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((997752066871 : Int) * 549755813888 - (498876033435 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G001082P02LogUp - q11EdgeS001G001082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (997752066870 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (498876033435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (997752066870 : Int) = (1 : Int) * 1099511627776 * (498876033435 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G001082P02LogUp - q11EdgeS001G001082P02LogDown) / q11EdgeS001G001082P02LogDown) = N3.frac (1) (997752066870) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5841934922759192949570702095467670834585303571158852710466826380780010366700382999537147364250909453967637547427025105566621736426342555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (924796000398695252933060175504092682463365213098349030857910472691181610052522418215286989123757111088135504865795365133753032456630658810239587091344261120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (213627876092098603427536900541445409649037364225718626128177319191662951922132678607731294487587892661359301623998729345896950497481682185165344618100524318720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-567348681825127890575752845411547211005690951451653113394622392259517507934598640847038364603253383985344905988374737818505275228448632 : Int) * 924796000398695252933060175504092682463365213098349030857910472691181610052522418215286989123757111088135504865795365133753032456630658810239587091344261120 - (15313976367123443720923931225426388963002081420695720870352459650268986065423043333302645901981681368939786792197989453771158689091667629173 : Int) * 5841934922759192949570702095467670834585303571158852710466826380780010366700382999537147364250909453967637547427025105566621736426342555) * (213627876092098603427536900541445409649037364225718626128177319191662951922132678607731294487587892661359301623998729345896950497481682185165344618100524318720 : Int) = (-20746806581116359674526292750088017255391292412555403398841564437980775675307095176560169476508052057205896850872811680321002055278455441707871449536628159891 : Int) * 5841934922759192949570702095467670834585303571158852710466826380780010366700382999537147364250909453967637547427025105566621736426342555 * 924796000398695252933060175504092682463365213098349030857910472691181610052522418215286989123757111088135504865795365133753032456630658810239587091344261120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P02LogY) * q11EdgeS001G001082P02LogP6) / ((1 : Rat) - (q11EdgeS001G001082P02LogY ^ 2))))) = N3.frac (-20746806581116359674526292750088017255391292412555403398841564437980775675307095176560169476508052057205896850872811680321002055278455441707871449536628159891) (213627876092098603427536900541445409649037364225718626128177319191662951922132678607731294487587892661359301623998729345896950497481682185165344618100524318720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G001082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (213627876092098603427536900541445409649037364225718626128177319191662951922132678607731294487587892661359301623998729345896950497481682185165344618100524318720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (20373141869745121329072656683105984654334770605632650959794742507139487449849384175084237526663579240928583300018189367856688546894233912006887876329472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-20746806581116359674526292750088017255391292412555403398841564437980775675307095176560169476508052057205896850872811680321002055278455441707871449536628159891 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 213627876092098603427536900541445409649037364225718626128177319191662951922132678607731294487587892661359301623998729345896950497481682185165344618100524318720) * (20373141869745121329072656683105984654334770605632650959794742507139487449849384175084237526663579240928583300018189367856688546894233912006887876329472000000000000000000000 : Int) = (26264602033937323491851631139050498334187354518843954422447927065886126803334347174707291764659916540528735253192053122938578391398029966956858318607007386700520133601303773 : Int) * 213627876092098603427536900541445409649037364225718626128177319191662951922132678607731294487587892661359301623998729345896950497481682185165344618100524318720 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P02LogY) * q11EdgeS001G001082P02LogP6) / ((1 : Rat) - (q11EdgeS001G001082P02LogY ^ 2))))) + ((q11EdgeS001G001082P02LogK : Rat) * L2.lo)) = N3.frac (26264602033937323491851631139050498334187354518843954422447927065886126803334347174707291764659916540528735253192053122938578391398029966956858318607007386700520133601303773) (20373141869745121329072656683105984654334770605632650959794742507139487449849384175084237526663579240928583300018189367856688546894233912006887876329472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5841934922759192949570702095467670834585303571158852710466826380780010366700382999537147364250909453967637547427025105566621736426342555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (924796000398695252933060175504092682463365213098349030857910472691181610052522418215286989123757111088135504865795365133753032456630658810239587091344261120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (42725575218419720685507380108289081929807472845143725225635463838332590384426535721546258897517578532271860324799745869179390099496336437033068923620104863744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-567348681825127890575752845411547211005690951451653113394622392259517507934598640847038364603253383985344905988374737818505275228448632 : Int) * 924796000398695252933060175504092682463365213098349030857910472691181610052522418215286989123757111088135504865795365133753032456630658810239587091344261120 + (15313976367123443720923931225426388963002081420695720870352459650268986065423043333302645901981681368939786792197989453771158689091667629173 : Int) * 5841934922759192949570702095467670834585303571158852710466826380780010366700382999537147364250909453967637547427025105566621736426342555) * (42725575218419720685507380108289081929807472845143725225635463838332590384426535721546258897517578532271860324799745869179390099496336437033068923620104863744 : Int) = (-4149361316223270519893842227811403637707013253112740498375989615311546714494147350457721450212406414276698027067203846027900811961465559886511417837236696393 : Int) * 5841934922759192949570702095467670834585303571158852710466826380780010366700382999537147364250909453967637547427025105566621736426342555 * 924796000398695252933060175504092682463365213098349030857910472691181610052522418215286989123757111088135504865795365133753032456630658810239587091344261120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P02LogY) * q11EdgeS001G001082P02LogP6) / ((1 : Rat) - (q11EdgeS001G001082P02LogY ^ 2))))) = N3.frac (-4149361316223270519893842227811403637707013253112740498375989615311546714494147350457721450212406414276698027067203846027900811961465559886511417837236696393) (42725575218419720685507380108289081929807472845143725225635463838332590384426535721546258897517578532271860324799745869179390099496336437033068923620104863744) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (42725575218419720685507380108289081929807472845143725225635463838332590384426535721546258897517578532271860324799745869179390099496336437033068923620104863744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (997752066870 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (213627876092098603427536900541445409649037364225718626128177319191662951922132678607731294487587892661359301623998729345896950497481682185165344618100524318720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4149361316223270519893842227811403637707013253112740498375989615311546714494147350457721450212406414276698027067203846027900811961465559886511417837236696393 : Int) * 997752066870 + (1 : Int) * 42725575218419720685507380108289081929807472845143725225635463838332590384426535721546258897517578532271860324799745869179390099496336437033068923620104863744) * (213627876092098603427536900541445409649037364225718626128177319191662951922132678607731294487587892661359301623998729345896950497481682185165344618100524318720 : Int) = (-20746806580902243420259730436748666677155505168519760906298215543545799908911396485660177491798574526281919953848674413426281900660835315958177371327042521709 : Int) * 42725575218419720685507380108289081929807472845143725225635463838332590384426535721546258897517578532271860324799745869179390099496336437033068923620104863744 * 997752066870 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P02LogY) * q11EdgeS001G001082P02LogP6) / ((1 : Rat) - (q11EdgeS001G001082P02LogY ^ 2))))) + ((q11EdgeS001G001082P02LogUp - q11EdgeS001G001082P02LogDown) / q11EdgeS001G001082P02LogDown)) = N3.frac (-20746806580902243420259730436748666677155505168519760906298215543545799908911396485660177491798574526281919953848674413426281900660835315958177371327042521709) (213627876092098603427536900541445409649037364225718626128177319191662951922132678607731294487587892661359301623998729345896950497481682185165344618100524318720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G001082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (213627876092098603427536900541445409649037364225718626128177319191662951922132678607731294487587892661359301623998729345896950497481682185165344618100524318720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (20373141869745121329072656683105984654334770605632650959794742507139487449849384175084237526663579240928583300018189367856688546894233912006887876329472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-20746806580902243420259730436748666677155505168519760906298215543545799908911396485660177491798574526281919953848674413426281900660835315958177371327042521709 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 213627876092098603427536900541445409649037364225718626128177319191662951922132678607731294487587892661359301623998729345896950497481682185165344618100524318720) * (20373141869745121329072656683105984654334770605632650959794742507139487449849384175084237526663579240928583300018189367856688546894233912006887876329472000000000000000000000 : Int) = (26264602033957743209134290485204095954683232838118716891915225919081928826139756923670010526919756827559855504466096497211634303212301663471129862033954885265462559256306467 : Int) * 213627876092098603427536900541445409649037364225718626128177319191662951922132678607731294487587892661359301623998729345896950497481682185165344618100524318720 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P02LogY) * q11EdgeS001G001082P02LogP6) / ((1 : Rat) - (q11EdgeS001G001082P02LogY ^ 2))))) + ((q11EdgeS001G001082P02LogUp - q11EdgeS001G001082P02LogDown) / q11EdgeS001G001082P02LogDown)) + ((q11EdgeS001G001082P02LogK : Rat) * L2.hi)) = N3.frac (26264602033957743209134290485204095954683232838118716891915225919081928826139756923670010526919756827559855504466096497211634303212301663471129862033954885265462559256306467) (20373141869745121329072656683105984654334770605632650959794742507139487449849384175084237526663579240928583300018189367856688546894233912006887876329472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (20373141869745121329072656683105984654334770605632650959794742507139487449849384175084237526663579240928583300018189367856688546894233912006887876329472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1417465971613 : Int) * 20373141869745121329072656683105984654334770605632650959794742507139487449849384175084237526663579240928583300018189367856688546894233912006887876329472000000000000000000000 ≤ (26264602033937323491851631139050498334187354518843954422447927065886126803334347174707291764659916540528735253192053122938578391398029966956858318607007386700520133601303773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15507053505928016388140041774611028486747549480122555877757713970514536187235772644318003614005030235861156267653269129263179658225512688891908003866449921830504447080398848 rfl
  have hInt115 : (26264602033937323491851631139050498334187354518843954422447927065886126803334347174707291764659916540528735253192053122938578391398029966956858318607007386700520133601303773 : Int) * 1099511627776 < ((1417465971613 : Int)+1) * 20373141869745121329072656683105984654334770605632650959794742507139487449849384175084237526663579240928583300018189367856688546894233912006887876329472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4866088363817104940932614908494956167587221125510095082037028536624951262613611530766233912658549005067427032364920238593508888668721223114979872463022078169495552919601151 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P02LogY) * q11EdgeS001G001082P02LogP6) / ((1 : Rat) - (q11EdgeS001G001082P02LogY ^ 2))))) + ((q11EdgeS001G001082P02LogK : Rat) * L2.lo))) = N3.frac (1417465971613) 1099511627776 := root129_rdn_cert (1417465971613 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (20373141869745121329072656683105984654334770605632650959794742507139487449849384175084237526663579240928583300018189367856688546894233912006887876329472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1417465971615 : Int)-1) * 20373141869745121329072656683105984654334770605632650959794742507139487449849384175084237526663579240928583300018189367856688546894233912006887876329472000000000000000000000 < (26264602033957743209134290485204095954683232838118716891915225919081928826139756923670010526919756827559855504466096497211634303212301663471129862033954885265462559256306467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17585628224365392246509349321448514957033897474233166597137313207984595918044822300046716354711540842054141271830386058176273533663048705123937617568248401484379524685627391 rfl
  have hInt119 : (26264602033957743209134290485204095954683232838118716891915225919081928826139756923670010526919756827559855504466096497211634303212301663471129862033954885265462559256306467 : Int) * 1099511627776 ≤ (1417465971615 : Int) * 20373141869745121329072656683105984654334770605632650959794742507139487449849384175084237526663579240928583300018189367856688546894233912006887876329472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2787513645379729082563307361657469697300873131399484362657429299154891531804561875037521171952038398874442028187803309680415013231185206882950258761223598515620475314372608 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P02LogY) * q11EdgeS001G001082P02LogP6) / ((1 : Rat) - (q11EdgeS001G001082P02LogY ^ 2))))) + ((q11EdgeS001G001082P02LogUp - q11EdgeS001G001082P02LogDown) / q11EdgeS001G001082P02LogDown)) + ((q11EdgeS001G001082P02LogK : Rat) * L2.hi))) = N3.frac (1417465971615) 1099511627776 := root129_rup_cert (1417465971615 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G001082P02LogPositive.lo = N3.frac (1417465971613) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G001082P02LogPositive.hi = N3.frac (1417465971615) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1417465971613 : Int) * 1099511627776 = (1417465971613 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P02LogY) * q11EdgeS001G001082P02LogP6) / ((1 : Rat) - (q11EdgeS001G001082P02LogY ^ 2))))) + ((q11EdgeS001G001082P02LogK : Rat) * L2.lo))) = q11EdgeS001G001082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1417465971615 : Int) * 1099511627776 = (1417465971615 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G001082P02LogY * q11EdgeS001G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P02LogY) * q11EdgeS001G001082P02LogP6) / ((1 : Rat) - (q11EdgeS001G001082P02LogY ^ 2))))) + ((q11EdgeS001G001082P02LogUp - q11EdgeS001G001082P02LogDown) / q11EdgeS001G001082P02LogDown)) + ((q11EdgeS001G001082P02LogK : Rat) * L2.hi))) = q11EdgeS001G001082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G001082P02LogValue : QI := ⟨((1417465971613 : Rat) / 1099511627776), ((1417465971615 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G001082P02LogValue_exact : logI q11EdgeS001G001082P02LogArgument = q11EdgeS001G001082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G001082P02LogArgument q11EdgeS001G001082P02LogK q11EdgeS001G001082P02LogPositive q11EdgeS001G001082P02LogValue q11EdgeS001G001082P02LogK_exact q11EdgeS001G001082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P02LogArgument = N3.frac (145486587198189753622560939489504521717081) (40081148318636128665559733340702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40081148318636128665559733340702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40081148318636128665559733340702024999999 rfl
  have hInt7 : (0 : Int) * 40081148318636128665559733340702025000000 < (145486587198189753622560939489504521717081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145486587198189753622560939489504521717080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G001082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082P02LogPositive.lo = N3.frac (1417465971613) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G001082P02LogPositive.hi = N3.frac (1417465971615) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G001082P02LogValue.lo = N3.frac (1417465971613) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G001082P02LogValue.hi = N3.frac (1417465971615) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1417465971613 : Int) * 1099511627776 = (1417465971613 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G001082P02LogPositive.lo = q11EdgeS001G001082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1417465971615 : Int) * 1099511627776 = (1417465971615 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G001082P02LogPositive.hi = q11EdgeS001G001082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G001082P02AtanMagnitude : Rat := ((381148160240271081509 : Rat) / 14583111590000000000)
def q11EdgeS001G001082P02AtanReduced : Rat := ((14583111590000000000 : Rat) / 381148160240271081509)
def q11EdgeS001G001082P02AtanRatio : Rat := ((14583111590000000000 : Rat) / 381148160240271081509)
def q11EdgeS001G001082P02AtanDown : Rat := ((5258552459 : Rat) / 137438953472)
def q11EdgeS001G001082P02AtanUp : Rat := ((42068419673 : Rat) / 1099511627776)
def q11EdgeS001G001082P02AtanIndex : Nat := 0
theorem q11EdgeS001G001082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G001082P02AtanArgument = q11EdgeS001G001082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G001082P02AtanArgument = N3.frac (381148160240271081509) (14583111590000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt5 : (0 : Int) * 14583111590000000000 ≤ (381148160240271081509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381148160240271081509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G001082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G001082P02AtanMagnitude = N3.frac (381148160240271081509) (14583111590000000000) := rfl
  have hInt8 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (381148160240271081509 : Int) * 14583111590000000000 = (381148160240271081509 : Int) * 14583111590000000000 := rfl
  have hBridge11 : q11EdgeS001G001082P02AtanArgument = q11EdgeS001G001082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G001082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G001082P02AtanMagnitude = q11EdgeS001G001082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G001082P02AtanMagnitude = N3.frac (381148160240271081509) (14583111590000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt5 : (1 : Int) * 14583111590000000000 < (381148160240271081509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366565048650271081508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G001082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (381148160240271081509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (381148160240271081509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14583111590000000000 * (381148160240271081509 : Int) = (14583111590000000000 : Int) * 1 * (381148160240271081509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G001082P02AtanMagnitude) = N3.frac (14583111590000000000) (381148160240271081509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G001082P02AtanReduced = N3.frac (14583111590000000000) (381148160240271081509) := rfl
  have hInt14 : (381148160240271081509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (381148160240271081509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14583111590000000000 : Int) * 381148160240271081509 = (14583111590000000000 : Int) * 381148160240271081509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G001082P02AtanMagnitude) = q11EdgeS001G001082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G001082P02AtanIndex_exact : atIdx q11EdgeS001G001082P02AtanReduced = q11EdgeS001G001082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G001082P02AtanReduced = N3.frac (14583111590000000000) (381148160240271081509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (381148160240271081509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381148160240271081508 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14583111590000000000 : Int) * 8 < (1 : Int) * 381148160240271081509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264483267520271081508 rfl
  have hBridge13 : q11EdgeS001G001082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G001082P02AtanIndex]
theorem q11EdgeS001G001082P02AtanRatio_exact : (q11EdgeS001G001082P02AtanReduced - (q11EdgeS001G001082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G001082P02AtanReduced * ((q11EdgeS001G001082P02AtanIndex : Rat) / 4)) = q11EdgeS001G001082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G001082P02AtanReduced = N3.frac (14583111590000000000) (381148160240271081509) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G001082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G001082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G001082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G001082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (381148160240271081509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381148160240271081509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14583111590000000000 : Int) * 1 - (0 : Int) * 381148160240271081509) * (381148160240271081509 : Int) = (14583111590000000000 : Int) * 381148160240271081509 * 1 := rfl
  have hBridge16 : (q11EdgeS001G001082P02AtanReduced - ((q11EdgeS001G001082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (14583111590000000000) (381148160240271081509) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (381148160240271081509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14583111590000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 381148160240271081509 * 1 := rfl
  have hBridge22 : (q11EdgeS001G001082P02AtanReduced * ((q11EdgeS001G001082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G001082P02AtanReduced * ((q11EdgeS001G001082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (381148160240271081509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (381148160240271081509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14583111590000000000 : Int) * 1 * (381148160240271081509 : Int) = (14583111590000000000 : Int) * 381148160240271081509 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082P02AtanReduced - ((q11EdgeS001G001082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082P02AtanReduced * ((q11EdgeS001G001082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14583111590000000000) (381148160240271081509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G001082P02AtanRatio = N3.frac (14583111590000000000) (381148160240271081509) := rfl
  have hInt35 : (381148160240271081509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (381148160240271081509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14583111590000000000 : Int) * 381148160240271081509 = (14583111590000000000 : Int) * 381148160240271081509 := rfl
  have hBridge38 : ((q11EdgeS001G001082P02AtanReduced - ((q11EdgeS001G001082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082P02AtanReduced * ((q11EdgeS001G001082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G001082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G001082P02AtanDown_exact : rdn q11EdgeS001G001082P02AtanRatio = q11EdgeS001G001082P02AtanDown := by
  have hBridge1 : q11EdgeS001G001082P02AtanRatio = N3.frac (14583111590000000000) (381148160240271081509) := rfl
  have hInt2 : 0 < (381148160240271081509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42068419672 : Int) * 381148160240271081509 ≤ (14583111590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161523311874068954952 rfl
  have hInt4 : (14583111590000000000 : Int) * 1099511627776 < ((42068419672 : Int)+1) * 381148160240271081509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219624848366202126556 rfl
  have hBridge5 : (rdn q11EdgeS001G001082P02AtanRatio) = N3.frac (42068419672) 1099511627776 := root129_rdn_cert (42068419672 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082P02AtanDown = N3.frac (5258552459) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42068419672 : Int) * 137438953472 = (5258552459 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G001082P02AtanRatio) = q11EdgeS001G001082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G001082P02AtanUp_exact : rup q11EdgeS001G001082P02AtanRatio = q11EdgeS001G001082P02AtanUp := by
  have hBridge1 : q11EdgeS001G001082P02AtanRatio = N3.frac (14583111590000000000) (381148160240271081509) := rfl
  have hInt2 : 0 < (381148160240271081509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42068419673 : Int)-1) * 381148160240271081509 < (14583111590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161523311874068954951 rfl
  have hInt4 : (14583111590000000000 : Int) * 1099511627776 ≤ (42068419673 : Int) * 381148160240271081509 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219624848366202126557 rfl
  have hBridge5 : (rup q11EdgeS001G001082P02AtanRatio) = N3.frac (42068419673) 1099511627776 := root129_rup_cert (42068419673 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082P02AtanUp = N3.frac (42068419673) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42068419673 : Int) * 1099511627776 = (42068419673 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G001082P02AtanRatio) = q11EdgeS001G001082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G001082P02AtanH0 : Rat := ((8328942177249589545850686731927090486127247747905152124836613152848406415464796543981425631321052505263112911482877 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G001082P02AtanH1 : Rat := ((146919510436810584650174188390394802644588012512499141257036429846574700624730498083275134043 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G001082P02AtanH2 : Rat := ((4665932299441881106320832777885341722791455357681261511558465194881677 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G001082P02AtanH3 : Rat := ((35284208497315289341892603214107415375576235279 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G001082P02AtanH4 : Rat := ((207535253880587894882495 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G001082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082P02AtanP1 : Rat := ((27652373964054946681 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G001082P02AtanP2 : Rat := ((764653785847943885638188246105752915761 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G001082P02AtanP3 : Rat := ((21144492439297730353800859467935608329383283944331139539241 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G001082P02AtanP4 : Rat := ((584695412211593228960704399045739821558650344718457194618980369603953162209121 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G001082P02AtanP5 : Rat := ((16168216193542235335768627020926146072936091661656470722012158774948335445060856774468489826877401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G001082P02AtanP6 : Rat := ((447089560515518883150694779226506451472845635373535910267417099028163728272467625245026239949916919887456741778856081 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G001082P02AtanH6_exact : hsum (-q11EdgeS001G001082P02AtanDown ^ 2) 6 0 = q11EdgeS001G001082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G001082P02AtanDown = N3.frac (5258552459) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5258552459 : Int) * (5258552459 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (27652373964054946681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P02AtanDown ^ 2) = (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) := pow_two q11EdgeS001G001082P02AtanDown
  have hBridge8 : (q11EdgeS001G001082P02AtanDown ^ 2) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P02AtanDown ^ 2)) = N3.frac (-27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G001082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G001082P02AtanH5_exact : hsum (-q11EdgeS001G001082P02AtanDown ^ 2) 5 1 = q11EdgeS001G001082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G001082P02AtanDown = N3.frac (5258552459) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5258552459 : Int) * (5258552459 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (27652373964054946681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P02AtanDown ^ 2) = (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) := pow_two q11EdgeS001G001082P02AtanDown
  have hBridge8 : (q11EdgeS001G001082P02AtanDown ^ 2) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P02AtanDown ^ 2)) = N3.frac (-27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-27652373964054946681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P02AtanDown ^ 2)) * q11EdgeS001G001082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082P02AtanDown ^ 2)) * q11EdgeS001G001082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082P02AtanDown ^ 2)) * q11EdgeS001G001082P02AtanH6)) = q11EdgeS001G001082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P02AtanDown ^ 2) 5 0 q11EdgeS001G001082P02AtanH6 q11EdgeS001G001082P02AtanH5 q11EdgeS001G001082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_338d884907907b7d : q11EdgeS001G001082P02AtanH4 = N3.frac (207535253880587894882495) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G001082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P02AtanH4_exact : hsum (-q11EdgeS001G001082P02AtanDown ^ 2) 4 2 = q11EdgeS001G001082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G001082P02AtanDown = N3.frac (5258552459) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5258552459 : Int) * (5258552459 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (27652373964054946681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P02AtanDown ^ 2) = (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) := pow_two q11EdgeS001G001082P02AtanDown
  have hBridge8 : (q11EdgeS001G001082P02AtanDown ^ 2) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P02AtanDown ^ 2)) = N3.frac (-27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P02AtanH4 = N3.frac (207535253880587894882495) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_338d884907907b7d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-27652373964054946681 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-27652373964054946681 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P02AtanDown ^ 2)) * q11EdgeS001G001082P02AtanH5) = N3.frac (-27652373964054946681) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-27652373964054946681 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207535253880587894882495 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082P02AtanDown ^ 2)) * q11EdgeS001G001082P02AtanH5)) = N3.frac (207535253880587894882495) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207535253880587894882495 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207535253880587894882495 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082P02AtanDown ^ 2)) * q11EdgeS001G001082P02AtanH5)) = q11EdgeS001G001082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P02AtanDown ^ 2) 4 1 q11EdgeS001G001082P02AtanH5 q11EdgeS001G001082P02AtanH4 q11EdgeS001G001082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2f8abb9e68588931 : q11EdgeS001G001082P02AtanH3 = N3.frac (35284208497315289341892603214107415375576235279) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G001082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P02AtanH3_exact : hsum (-q11EdgeS001G001082P02AtanDown ^ 2) 3 3 = q11EdgeS001G001082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G001082P02AtanDown = N3.frac (5258552459) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5258552459 : Int) * (5258552459 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (27652373964054946681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P02AtanDown ^ 2) = (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) := pow_two q11EdgeS001G001082P02AtanDown
  have hBridge8 : (q11EdgeS001G001082P02AtanDown ^ 2) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P02AtanDown ^ 2)) = N3.frac (-27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P02AtanH3 = N3.frac (35284208497315289341892603214107415375576235279) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2f8abb9e68588931
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P02AtanH4 = N3.frac (207535253880587894882495) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_338d884907907b7d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-27652373964054946681 : Int) * (207535253880587894882495 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-5738842451031102042853504252512749985249095 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P02AtanDown ^ 2)) * q11EdgeS001G001082P02AtanH4) = N3.frac (-5738842451031102042853504252512749985249095) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-5738842451031102042853504252512749985249095 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35284208497315289341892603214107415375576235279 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082P02AtanDown ^ 2)) * q11EdgeS001G001082P02AtanH4)) = N3.frac (35284208497315289341892603214107415375576235279) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35284208497315289341892603214107415375576235279 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35284208497315289341892603214107415375576235279 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082P02AtanDown ^ 2)) * q11EdgeS001G001082P02AtanH4)) = q11EdgeS001G001082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P02AtanDown ^ 2) 3 2 q11EdgeS001G001082P02AtanH4 q11EdgeS001G001082P02AtanH3 q11EdgeS001G001082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_98e3131a30c2c366 : q11EdgeS001G001082P02AtanH2 = N3.frac (4665932299441881106320832777885341722791455357681261511558465194881677) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G001082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P02AtanH2_exact : hsum (-q11EdgeS001G001082P02AtanDown ^ 2) 2 4 = q11EdgeS001G001082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G001082P02AtanDown = N3.frac (5258552459) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5258552459 : Int) * (5258552459 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (27652373964054946681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P02AtanDown ^ 2) = (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) := pow_two q11EdgeS001G001082P02AtanDown
  have hBridge8 : (q11EdgeS001G001082P02AtanDown ^ 2) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P02AtanDown ^ 2)) = N3.frac (-27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P02AtanH2 = N3.frac (4665932299441881106320832777885341722791455357681261511558465194881677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_98e3131a30c2c366
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P02AtanH3 = N3.frac (35284208497315289341892603214107415375576235279) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2f8abb9e68588931
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-27652373964054946681 : Int) * (35284208497315289341892603214107415375576235279 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-975692128393447621045517188161858283235982704778534158547056158999 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P02AtanDown ^ 2)) * q11EdgeS001G001082P02AtanH3) = N3.frac (-975692128393447621045517188161858283235982704778534158547056158999) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-975692128393447621045517188161858283235982704778534158547056158999 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4665932299441881106320832777885341722791455357681261511558465194881677 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082P02AtanDown ^ 2)) * q11EdgeS001G001082P02AtanH3)) = N3.frac (4665932299441881106320832777885341722791455357681261511558465194881677) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4665932299441881106320832777885341722791455357681261511558465194881677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4665932299441881106320832777885341722791455357681261511558465194881677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082P02AtanDown ^ 2)) * q11EdgeS001G001082P02AtanH3)) = q11EdgeS001G001082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P02AtanDown ^ 2) 2 3 q11EdgeS001G001082P02AtanH3 q11EdgeS001G001082P02AtanH2 q11EdgeS001G001082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d140165911f45720 : q11EdgeS001G001082P02AtanH1 = N3.frac (146919510436810584650174188390394802644588012512499141257036429846574700624730498083275134043) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G001082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P02AtanH1_exact : hsum (-q11EdgeS001G001082P02AtanDown ^ 2) 1 5 = q11EdgeS001G001082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G001082P02AtanDown = N3.frac (5258552459) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5258552459 : Int) * (5258552459 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (27652373964054946681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P02AtanDown ^ 2) = (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) := pow_two q11EdgeS001G001082P02AtanDown
  have hBridge8 : (q11EdgeS001G001082P02AtanDown ^ 2) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P02AtanDown ^ 2)) = N3.frac (-27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P02AtanH1 = N3.frac (146919510436810584650174188390394802644588012512499141257036429846574700624730498083275134043) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d140165911f45720
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P02AtanH2 = N3.frac (4665932299441881106320832777885341722791455357681261511558465194881677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_98e3131a30c2c366
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-27652373964054946681 : Int) * (4665932299441881106320832777885341722791455357681261511558465194881677 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-129024104835129702329234741657183356314862155260631835759958841194699451935370394338864037 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P02AtanDown ^ 2)) * q11EdgeS001G001082P02AtanH2) = N3.frac (-129024104835129702329234741657183356314862155260631835759958841194699451935370394338864037) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-129024104835129702329234741657183356314862155260631835759958841194699451935370394338864037 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146919510436810584650174188390394802644588012512499141257036429846574700624730498083275134043 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082P02AtanDown ^ 2)) * q11EdgeS001G001082P02AtanH2)) = N3.frac (146919510436810584650174188390394802644588012512499141257036429846574700624730498083275134043) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146919510436810584650174188390394802644588012512499141257036429846574700624730498083275134043 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146919510436810584650174188390394802644588012512499141257036429846574700624730498083275134043 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082P02AtanDown ^ 2)) * q11EdgeS001G001082P02AtanH2)) = q11EdgeS001G001082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P02AtanDown ^ 2) 1 4 q11EdgeS001G001082P02AtanH2 q11EdgeS001G001082P02AtanH1 q11EdgeS001G001082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a9e60f9eb0fc5336 : q11EdgeS001G001082P02AtanH0 = N3.frac (8328942177249589545850686731927090486127247747905152124836613152848406415464796543981425631321052505263112911482877) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G001082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P02AtanH0_exact : hsum (-q11EdgeS001G001082P02AtanDown ^ 2) 0 6 = q11EdgeS001G001082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G001082P02AtanDown = N3.frac (5258552459) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5258552459 : Int) * (5258552459 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (27652373964054946681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P02AtanDown ^ 2) = (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) := pow_two q11EdgeS001G001082P02AtanDown
  have hBridge8 : (q11EdgeS001G001082P02AtanDown ^ 2) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P02AtanDown ^ 2)) = N3.frac (-27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P02AtanH0 = N3.frac (8328942177249589545850686731927090486127247747905152124836613152848406415464796543981425631321052505263112911482877) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a9e60f9eb0fc5336
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P02AtanH1 = N3.frac (146919510436810584650174188390394802644588012512499141257036429846574700624730498083275134043) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d140165911f45720
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-27652373964054946681 : Int) * (146919510436810584650174188390394802644588012512499141257036429846574700624730498083275134043 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-4062673245214560017652742376963580926054044829392107612168380703316359085852550778732606787848416086677492961283 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P02AtanDown ^ 2)) * q11EdgeS001G001082P02AtanH1) = N3.frac (-4062673245214560017652742376963580926054044829392107612168380703316359085852550778732606787848416086677492961283) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-4062673245214560017652742376963580926054044829392107612168380703316359085852550778732606787848416086677492961283 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8328942177249589545850686731927090486127247747905152124836613152848406415464796543981425631321052505263112911482877 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082P02AtanDown ^ 2)) * q11EdgeS001G001082P02AtanH1)) = N3.frac (8328942177249589545850686731927090486127247747905152124836613152848406415464796543981425631321052505263112911482877) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8328942177249589545850686731927090486127247747905152124836613152848406415464796543981425631321052505263112911482877 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8328942177249589545850686731927090486127247747905152124836613152848406415464796543981425631321052505263112911482877 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082P02AtanDown ^ 2)) * q11EdgeS001G001082P02AtanH1)) = q11EdgeS001G001082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P02AtanDown ^ 2) 0 5 q11EdgeS001G001082P02AtanH1 q11EdgeS001G001082P02AtanH0 q11EdgeS001G001082P02AtanH1_exact hBridge33
theorem q11EdgeS001G001082P02AtanP0_exact : (q11EdgeS001G001082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G001082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G001082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_600ae646c670206c : q11EdgeS001G001082P02AtanP1 = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G001082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P02AtanP1_exact : (q11EdgeS001G001082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G001082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G001082P02AtanP1 = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_600ae646c670206c
  have hBridge2 : q11EdgeS001G001082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082P02AtanDown = N3.frac (5258552459) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5258552459 : Int) * (5258552459 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (27652373964054946681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P02AtanDown ^ 2) = (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) := pow_two q11EdgeS001G001082P02AtanDown
  have hBridge10 : (q11EdgeS001G001082P02AtanDown ^ 2) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (27652373964054946681 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (27652373964054946681 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P02AtanP0 * (q11EdgeS001G001082P02AtanDown ^ 2)) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27652373964054946681 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (27652373964054946681 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P02AtanP0 * (q11EdgeS001G001082P02AtanDown ^ 2)) = q11EdgeS001G001082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P02AtanDown ^ 2) 0 q11EdgeS001G001082P02AtanP0 q11EdgeS001G001082P02AtanP1 q11EdgeS001G001082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_64722a8cdfeda724 : q11EdgeS001G001082P02AtanP2 = N3.frac (764653785847943885638188246105752915761) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G001082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P02AtanP2_exact : (q11EdgeS001G001082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G001082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G001082P02AtanP2 = N3.frac (764653785847943885638188246105752915761) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_64722a8cdfeda724
  have hBridge2 : q11EdgeS001G001082P02AtanP1 = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_600ae646c670206c
  have hBridge3 : q11EdgeS001G001082P02AtanDown = N3.frac (5258552459) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5258552459 : Int) * (5258552459 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (27652373964054946681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P02AtanDown ^ 2) = (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) := pow_two q11EdgeS001G001082P02AtanDown
  have hBridge10 : (q11EdgeS001G001082P02AtanDown ^ 2) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27652373964054946681 : Int) * (27652373964054946681 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (764653785847943885638188246105752915761 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P02AtanP1 * (q11EdgeS001G001082P02AtanDown ^ 2)) = N3.frac (764653785847943885638188246105752915761) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (764653785847943885638188246105752915761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (764653785847943885638188246105752915761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P02AtanP1 * (q11EdgeS001G001082P02AtanDown ^ 2)) = q11EdgeS001G001082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P02AtanDown ^ 2) 1 q11EdgeS001G001082P02AtanP1 q11EdgeS001G001082P02AtanP2 q11EdgeS001G001082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_aceb87b1145084a8 : q11EdgeS001G001082P02AtanP3 = N3.frac (21144492439297730353800859467935608329383283944331139539241) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G001082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P02AtanP3_exact : (q11EdgeS001G001082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G001082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G001082P02AtanP3 = N3.frac (21144492439297730353800859467935608329383283944331139539241) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_aceb87b1145084a8
  have hBridge2 : q11EdgeS001G001082P02AtanP2 = N3.frac (764653785847943885638188246105752915761) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_64722a8cdfeda724
  have hBridge3 : q11EdgeS001G001082P02AtanDown = N3.frac (5258552459) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5258552459 : Int) * (5258552459 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (27652373964054946681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P02AtanDown ^ 2) = (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) := pow_two q11EdgeS001G001082P02AtanDown
  have hBridge10 : (q11EdgeS001G001082P02AtanDown ^ 2) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (764653785847943885638188246105752915761 : Int) * (27652373964054946681 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (21144492439297730353800859467935608329383283944331139539241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P02AtanP2 * (q11EdgeS001G001082P02AtanDown ^ 2)) = N3.frac (21144492439297730353800859467935608329383283944331139539241) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21144492439297730353800859467935608329383283944331139539241 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (21144492439297730353800859467935608329383283944331139539241 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P02AtanP2 * (q11EdgeS001G001082P02AtanDown ^ 2)) = q11EdgeS001G001082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P02AtanDown ^ 2) 2 q11EdgeS001G001082P02AtanP2 q11EdgeS001G001082P02AtanP3 q11EdgeS001G001082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_094153df13c5f01b : q11EdgeS001G001082P02AtanP4 = N3.frac (584695412211593228960704399045739821558650344718457194618980369603953162209121) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G001082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P02AtanP4_exact : (q11EdgeS001G001082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G001082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G001082P02AtanP4 = N3.frac (584695412211593228960704399045739821558650344718457194618980369603953162209121) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_094153df13c5f01b
  have hBridge2 : q11EdgeS001G001082P02AtanP3 = N3.frac (21144492439297730353800859467935608329383283944331139539241) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_aceb87b1145084a8
  have hBridge3 : q11EdgeS001G001082P02AtanDown = N3.frac (5258552459) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5258552459 : Int) * (5258552459 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (27652373964054946681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P02AtanDown ^ 2) = (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) := pow_two q11EdgeS001G001082P02AtanDown
  have hBridge10 : (q11EdgeS001G001082P02AtanDown ^ 2) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21144492439297730353800859467935608329383283944331139539241 : Int) * (27652373964054946681 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (584695412211593228960704399045739821558650344718457194618980369603953162209121 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P02AtanP3 * (q11EdgeS001G001082P02AtanDown ^ 2)) = N3.frac (584695412211593228960704399045739821558650344718457194618980369603953162209121) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (584695412211593228960704399045739821558650344718457194618980369603953162209121 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (584695412211593228960704399045739821558650344718457194618980369603953162209121 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P02AtanP3 * (q11EdgeS001G001082P02AtanDown ^ 2)) = q11EdgeS001G001082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P02AtanDown ^ 2) 3 q11EdgeS001G001082P02AtanP3 q11EdgeS001G001082P02AtanP4 q11EdgeS001G001082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_502cfd6954ca5c8d : q11EdgeS001G001082P02AtanP5 = N3.frac (16168216193542235335768627020926146072936091661656470722012158774948335445060856774468489826877401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G001082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P02AtanP5_exact : (q11EdgeS001G001082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G001082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G001082P02AtanP5 = N3.frac (16168216193542235335768627020926146072936091661656470722012158774948335445060856774468489826877401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_502cfd6954ca5c8d
  have hBridge2 : q11EdgeS001G001082P02AtanP4 = N3.frac (584695412211593228960704399045739821558650344718457194618980369603953162209121) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_094153df13c5f01b
  have hBridge3 : q11EdgeS001G001082P02AtanDown = N3.frac (5258552459) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5258552459 : Int) * (5258552459 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (27652373964054946681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P02AtanDown ^ 2) = (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) := pow_two q11EdgeS001G001082P02AtanDown
  have hBridge10 : (q11EdgeS001G001082P02AtanDown ^ 2) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (584695412211593228960704399045739821558650344718457194618980369603953162209121 : Int) * (27652373964054946681 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (16168216193542235335768627020926146072936091661656470722012158774948335445060856774468489826877401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P02AtanP4 * (q11EdgeS001G001082P02AtanDown ^ 2)) = N3.frac (16168216193542235335768627020926146072936091661656470722012158774948335445060856774468489826877401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16168216193542235335768627020926146072936091661656470722012158774948335445060856774468489826877401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (16168216193542235335768627020926146072936091661656470722012158774948335445060856774468489826877401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P02AtanP4 * (q11EdgeS001G001082P02AtanDown ^ 2)) = q11EdgeS001G001082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P02AtanDown ^ 2) 4 q11EdgeS001G001082P02AtanP4 q11EdgeS001G001082P02AtanP5 q11EdgeS001G001082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4cda4837fc1a984c : q11EdgeS001G001082P02AtanP6 = N3.frac (447089560515518883150694779226506451472845635373535910267417099028163728272467625245026239949916919887456741778856081) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G001082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P02AtanP6_exact : (q11EdgeS001G001082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G001082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G001082P02AtanP6 = N3.frac (447089560515518883150694779226506451472845635373535910267417099028163728272467625245026239949916919887456741778856081) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_4cda4837fc1a984c
  have hBridge2 : q11EdgeS001G001082P02AtanP5 = N3.frac (16168216193542235335768627020926146072936091661656470722012158774948335445060856774468489826877401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_502cfd6954ca5c8d
  have hBridge3 : q11EdgeS001G001082P02AtanDown = N3.frac (5258552459) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5258552459 : Int) * (5258552459 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (27652373964054946681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P02AtanDown ^ 2) = (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanDown) := pow_two q11EdgeS001G001082P02AtanDown
  have hBridge10 : (q11EdgeS001G001082P02AtanDown ^ 2) = N3.frac (27652373964054946681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16168216193542235335768627020926146072936091661656470722012158774948335445060856774468489826877401 : Int) * (27652373964054946681 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (447089560515518883150694779226506451472845635373535910267417099028163728272467625245026239949916919887456741778856081 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P02AtanP5 * (q11EdgeS001G001082P02AtanDown ^ 2)) = N3.frac (447089560515518883150694779226506451472845635373535910267417099028163728272467625245026239949916919887456741778856081) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (447089560515518883150694779226506451472845635373535910267417099028163728272467625245026239949916919887456741778856081 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (447089560515518883150694779226506451472845635373535910267417099028163728272467625245026239949916919887456741778856081 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P02AtanP5 * (q11EdgeS001G001082P02AtanDown ^ 2)) = q11EdgeS001G001082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P02AtanDown ^ 2) 5 q11EdgeS001G001082P02AtanP5 q11EdgeS001G001082P02AtanP6 q11EdgeS001G001082P02AtanP5_exact hBridge19
def q11EdgeS001G001082P02AtanSeries : QI := ⟨((10755214821189512659698198226963018161081246884863067837900340122968892178131981433163855918504138120521173541177166012196853258673875865356504503021 : Rat) / (45045 * 2 ^ 481)), ((10755214821445297444240116980065053694368510618665731376125085366005179073797974044746204145464143223248751458642685457297907568276522417121045933331 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G001082P02AtanShifted : QI := ⟨((10755214821189512659698198226963018161081246884863067837900340122968892178131981433163855918504138120521173541177166012196853258673875865356504503021 : Rat) / (45045 * 2 ^ 481)), ((10755214821445297444240116980065053694368510618665731376125085366005179073797974044746204145464143223248751458642685457297907568276522417121045933331 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G001082P02AtanPositive : QI := ⟨((8220918961025711075973374093424704831631288486972343766216070598979205832278371392389605229181389178579997928144791318884617314013330890485794181203960983600512889 : Rat) / (859165191650390625 * 2 ^ 481)), ((8220918961030589783591097756518116739474174538264057391182676763461317251013312872340426093414622983784594825300371255932766391442649970171916998643130589010444423 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G001082P02AtanValue : QI := ⟨((1685060916543 : Rat) / 1099511627776), ((1685060916545 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_59fd395e045258c7 : q11EdgeS001G001082P02AtanSeries.lo = N3.frac (10755214821189512659698198226963018161081246884863067837900340122968892178131981433163855918504138120521173541177166012196853258673875865356504503021) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G001082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_173416308e09c44d : q11EdgeS001G001082P02AtanSeries.hi = N3.frac (10755214821445297444240116980065053694368510618665731376125085366005179073797974044746204145464143223248751458642685457297907568276522417121045933331) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G001082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P02AtanSeries_exact : atser q11EdgeS001G001082P02AtanRatio = q11EdgeS001G001082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G001082P02AtanRatio q11EdgeS001G001082P02AtanDown q11EdgeS001G001082P02AtanUp q11EdgeS001G001082P02AtanH0 q11EdgeS001G001082P02AtanP6 q11EdgeS001G001082P02AtanSeries
    q11EdgeS001G001082P02AtanDown_exact q11EdgeS001G001082P02AtanUp_exact q11EdgeS001G001082P02AtanH0_exact q11EdgeS001G001082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P02AtanDown = N3.frac (5258552459) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G001082P02AtanUp = N3.frac (42068419673) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G001082P02AtanH0 = N3.frac (8328942177249589545850686731927090486127247747905152124836613152848406415464796543981425631321052505263112911482877) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a9e60f9eb0fc5336
  have hBridge7 : q11EdgeS001G001082P02AtanP6 = N3.frac (447089560515518883150694779226506451472845635373535910267417099028163728272467625245026239949916919887456741778856081) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_4cda4837fc1a984c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (5258552459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5258552459 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G001082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5258552459 : Int) * (8328942177249589545850686731927090486127247747905152124836613152848406415464796543981425631321052505263112911482877 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (43798179367044642963073821961013875484539944031648849804828647068142730410273781494288227403908948070019452842672932184744543 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanH0) = N3.frac (43798179367044642963073821961013875484539944031648849804828647068142730410273781494288227403908948070019452842672932184744543) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5258552459 : Int) * (447089560515518883150694779226506451472845635373535910267417099028163728272467625245026239949916919887456741778856081 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (2351043907842111130653019698860007618371896587620924644461529533673196883561792452730123211608159655919891652737331678949653179 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanP6) = N3.frac (2351043907842111130653019698860007618371896587620924644461529533673196883561792452730123211608159655919891652737331678949653179) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2351043907842111130653019698860007618371896587620924644461529533673196883561792452730123211608159655919891652737331678949653179 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (2351043907842111130653019698860007618371896587620924644461529533673196883561792452730123211608159655919891652737331678949653179 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanP6) / (13 : Rat)) = N3.frac (2351043907842111130653019698860007618371896587620924644461529533673196883561792452730123211608159655919891652737331678949653179) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((43798179367044642963073821961013875484539944031648849804828647068142730410273781494288227403908948070019452842672932184744543 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (2351043907842111130653019698860007618371896587620924644461529533673196883561792452730123211608159655919891652737331678949653179 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10755214821189512659698198226963018161081246884863067837900340122968892178131981433163855918504138120521173541177166012196853258673875865356504503021 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanH0) - ((q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanP6) / (13 : Rat))) = N3.frac (10755214821189512659698198226963018161081246884863067837900340122968892178131981433163855918504138120521173541177166012196853258673875865356504503021) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((43798179367044642963073821961013875484539944031648849804828647068142730410273781494288227403908948070019452842672932184744543 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (2351043907842111130653019698860007618371896587620924644461529533673196883561792452730123211608159655919891652737331678949653179 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10755214821189512675990932508308848296506673397962920633217583475181899964250381101519110321587359817940927397621712427721702412143584400477601033491 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanH0) + ((q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanP6) / (13 : Rat))) = N3.frac (10755214821189512675990932508308848296506673397962920633217583475181899964250381101519110321587359817940927397621712427721702412143584400477601033491) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((42068419673 : Int) * 137438953472 - (5258552459 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G001082P02AtanUp - q11EdgeS001G001082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10755214821189512675990932508308848296506673397962920633217583475181899964250381101519110321587359817940927397621712427721702412143584400477601033491 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10755214821445297444240116980065053694368510618665731376125085366005179073797974044746204145464143223248751458642685457297907568276522417121045933331 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanH0) + ((q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G001082P02AtanUp - q11EdgeS001G001082P02AtanDown)) = N3.frac (10755214821445297444240116980065053694368510618665731376125085366005179073797974044746204145464143223248751458642685457297907568276522417121045933331) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G001082P02AtanSeries.lo = N3.frac (10755214821189512659698198226963018161081246884863067837900340122968892178131981433163855918504138120521173541177166012196853258673875865356504503021) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_59fd395e045258c7
  have hBridge52 : q11EdgeS001G001082P02AtanSeries.hi = N3.frac (10755214821445297444240116980065053694368510618665731376125085366005179073797974044746204145464143223248751458642685457297907568276522417121045933331) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_173416308e09c44d
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10755214821189512659698198226963018161081246884863067837900340122968892178131981433163855918504138120521173541177166012196853258673875865356504503021 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10755214821189512659698198226963018161081246884863067837900340122968892178131981433163855918504138120521173541177166012196853258673875865356504503021 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanH0) - ((q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanP6) / (13 : Rat))) = q11EdgeS001G001082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10755214821445297444240116980065053694368510618665731376125085366005179073797974044746204145464143223248751458642685457297907568276522417121045933331 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10755214821445297444240116980065053694368510618665731376125085366005179073797974044746204145464143223248751458642685457297907568276522417121045933331 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanH0) + ((q11EdgeS001G001082P02AtanDown * q11EdgeS001G001082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G001082P02AtanUp - q11EdgeS001G001082P02AtanDown)) = q11EdgeS001G001082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_46e3f421e268fd69 : q11EdgeS001G001082P02AtanShifted.lo = N3.frac (10755214821189512659698198226963018161081246884863067837900340122968892178131981433163855918504138120521173541177166012196853258673875865356504503021) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G001082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5fcea4cc421f476c : q11EdgeS001G001082P02AtanShifted.hi = N3.frac (10755214821445297444240116980065053694368510618665731376125085366005179073797974044746204145464143223248751458642685457297907568276522417121045933331) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G001082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P02AtanShifted_exact : atanS q11EdgeS001G001082P02AtanReduced = q11EdgeS001G001082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G001082P02AtanReduced q11EdgeS001G001082P02AtanRatio q11EdgeS001G001082P02AtanIndex q11EdgeS001G001082P02AtanSeries q11EdgeS001G001082P02AtanShifted
    q11EdgeS001G001082P02AtanIndex_exact q11EdgeS001G001082P02AtanRatio_exact q11EdgeS001G001082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P02AtanSeries.lo = N3.frac (10755214821189512659698198226963018161081246884863067837900340122968892178131981433163855918504138120521173541177166012196853258673875865356504503021) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_59fd395e045258c7
  have hBridge5 : q11EdgeS001G001082P02AtanSeries.hi = N3.frac (10755214821445297444240116980065053694368510618665731376125085366005179073797974044746204145464143223248751458642685457297907568276522417121045933331) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_173416308e09c44d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (10755214821189512659698198226963018161081246884863067837900340122968892178131981433163855918504138120521173541177166012196853258673875865356504503021 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10755214821189512659698198226963018161081246884863067837900340122968892178131981433163855918504138120521173541177166012196853258673875865356504503021 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G001082P02AtanSeries.lo) = N3.frac (10755214821189512659698198226963018161081246884863067837900340122968892178131981433163855918504138120521173541177166012196853258673875865356504503021) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (10755214821445297444240116980065053694368510618665731376125085366005179073797974044746204145464143223248751458642685457297907568276522417121045933331 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (10755214821445297444240116980065053694368510618665731376125085366005179073797974044746204145464143223248751458642685457297907568276522417121045933331 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G001082P02AtanSeries.hi) = N3.frac (10755214821445297444240116980065053694368510618665731376125085366005179073797974044746204145464143223248751458642685457297907568276522417121045933331) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G001082P02AtanShifted.lo = N3.frac (10755214821189512659698198226963018161081246884863067837900340122968892178131981433163855918504138120521173541177166012196853258673875865356504503021) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_46e3f421e268fd69
  have hBridge17 : q11EdgeS001G001082P02AtanShifted.hi = N3.frac (10755214821445297444240116980065053694368510618665731376125085366005179073797974044746204145464143223248751458642685457297907568276522417121045933331) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5fcea4cc421f476c
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10755214821189512659698198226963018161081246884863067837900340122968892178131981433163855918504138120521173541177166012196853258673875865356504503021 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10755214821189512659698198226963018161081246884863067837900340122968892178131981433163855918504138120521173541177166012196853258673875865356504503021 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G001082P02AtanSeries.lo) = q11EdgeS001G001082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10755214821445297444240116980065053694368510618665731376125085366005179073797974044746204145464143223248751458642685457297907568276522417121045933331 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (10755214821445297444240116980065053694368510618665731376125085366005179073797974044746204145464143223248751458642685457297907568276522417121045933331 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G001082P02AtanSeries.hi) = q11EdgeS001G001082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G001082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4479d4f50f459a63 : q11EdgeS001G001082P02AtanPositive.lo = N3.frac (8220918961025711075973374093424704831631288486972343766216070598979205832278371392389605229181389178579997928144791318884617314013330890485794181203960983600512889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G001082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_316196d031646b87 : q11EdgeS001G001082P02AtanPositive.hi = N3.frac (8220918961030589783591097756518116739474174538264057391182676763461317251013312872340426093414622983784594825300371255932766391442649970171916998643130589010444423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G001082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P02AtanPositive_exact : atanP q11EdgeS001G001082P02AtanMagnitude = q11EdgeS001G001082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G001082P02AtanMagnitude q11EdgeS001G001082P02AtanReduced q11EdgeS001G001082P02AtanShifted q11EdgeS001G001082P02AtanPositive
    q11EdgeS001G001082P02AtanReduced_exact q11EdgeS001G001082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P02AtanMagnitude = N3.frac (381148160240271081509) (14583111590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt7 : (1 : Int) * 14583111590000000000 < (381148160240271081509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366565048650271081508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G001082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G001082P02AtanShifted.lo = N3.frac (10755214821189512659698198226963018161081246884863067837900340122968892178131981433163855918504138120521173541177166012196853258673875865356504503021) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_46e3f421e268fd69
  have hBridge24 : q11EdgeS001G001082P02AtanShifted.hi = N3.frac (10755214821445297444240116980065053694368510618665731376125085366005179073797974044746204145464143223248751458642685457297907568276522417121045933331) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5fcea4cc421f476c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (10755214821445297444240116980065053694368510618665731376125085366005179073797974044746204145464143223248751458642685457297907568276522417121045933331 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8220918961025711075973374093424704831631288486972343766216070598979205832278371392389605229181389178579997928144791318884617314013330890485794181203960983600512889 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082P02AtanShifted.hi) = N3.frac (8220918961025711075973374093424704831631288486972343766216070598979205832278371392389605229181389178579997928144791318884617314013330890485794181203960983600512889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (10755214821189512659698198226963018161081246884863067837900340122968892178131981433163855918504138120521173541177166012196853258673875865356504503021 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8220918961030589783591097756518116739474174538264057391182676763461317251013312872340426093414622983784594825300371255932766391442649970171916998643130589010444423 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082P02AtanShifted.lo) = N3.frac (8220918961030589783591097756518116739474174538264057391182676763461317251013312872340426093414622983784594825300371255932766391442649970171916998643130589010444423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G001082P02AtanPositive.lo = N3.frac (8220918961025711075973374093424704831631288486972343766216070598979205832278371392389605229181389178579997928144791318884617314013330890485794181203960983600512889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4479d4f50f459a63
  have hBridge46 : q11EdgeS001G001082P02AtanPositive.hi = N3.frac (8220918961030589783591097756518116739474174538264057391182676763461317251013312872340426093414622983784594825300371255932766391442649970171916998643130589010444423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_316196d031646b87
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8220918961025711075973374093424704831631288486972343766216070598979205832278371392389605229181389178579997928144791318884617314013330890485794181203960983600512889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8220918961025711075973374093424704831631288486972343766216070598979205832278371392389605229181389178579997928144791318884617314013330890485794181203960983600512889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082P02AtanShifted.hi) = q11EdgeS001G001082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8220918961030589783591097756518116739474174538264057391182676763461317251013312872340426093414622983784594825300371255932766391442649970171916998643130589010444423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8220918961030589783591097756518116739474174538264057391182676763461317251013312872340426093414622983784594825300371255932766391442649970171916998643130589010444423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082P02AtanShifted.lo) = q11EdgeS001G001082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G001082P02AtanValue_exact : atanI q11EdgeS001G001082P02AtanArgument = q11EdgeS001G001082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G001082P02AtanArgument q11EdgeS001G001082P02AtanMagnitude q11EdgeS001G001082P02AtanPositive q11EdgeS001G001082P02AtanValue
    q11EdgeS001G001082P02AtanMagnitude_exact q11EdgeS001G001082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P02AtanArgument = N3.frac (381148160240271081509) (14583111590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt7 : (0 : Int) * 14583111590000000000 ≤ (381148160240271081509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381148160240271081509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G001082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082P02AtanPositive.lo = N3.frac (8220918961025711075973374093424704831631288486972343766216070598979205832278371392389605229181389178579997928144791318884617314013330890485794181203960983600512889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4479d4f50f459a63
  have hBridge10 : q11EdgeS001G001082P02AtanPositive.hi = N3.frac (8220918961030589783591097756518116739474174538264057391182676763461317251013312872340426093414622983784594825300371255932766391442649970171916998643130589010444423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_316196d031646b87
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1685060916543 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8220918961025711075973374093424704831631288486972343766216070598979205832278371392389605229181389178579997928144791318884617314013330890485794181203960983600512889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2415278847648252045846434593488560786898818779240832324895920527886935764476828173164686143826361041633732824753710958227409784901403449989102137393967892858404864 rfl
  have hInt13 : (8220918961025711075973374093424704831631288486972343766216070598979205832278371392389605229181389178579997928144791318884617314013330890485794181203960983600512889 : Int) * 1099511627776 < ((1685060916543 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2948916535384885087278262031878915723814590771858701728542293783572600596269034496143754576254777410548823484464266997717622489896934135903454662606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G001082P02AtanPositive.lo) = N3.frac (1685060916543) 1099511627776 := root129_rdn_cert (1685060916543 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1685060916545 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8220918961030589783591097756518116739474174538264057391182676763461317251013312872340426093414622983784594825300371255932766391442649970171916998643130589010444423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2415279218821630868312480302114427393622484435612035823500028263079648712560482364322244700642057698901737420633733614505660403086220024893198043411404597911093247 rfl
  have hInt17 : (8220918961030589783591097756518116739474174538264057391182676763461317251013312872340426093414622983784594825300371255932766391442649970171916998643130589010444423 : Int) * 1099511627776 ≤ (1685060916545 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2948916164211506264812216323253049117090925115487498229938186048379887648185380304986196019439080753280818888584244341439371871712117560999358756588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G001082P02AtanPositive.hi) = N3.frac (1685060916545) 1099511627776 := root129_rup_cert (1685060916545 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G001082P02AtanValue.lo = N3.frac (1685060916543) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G001082P02AtanValue.hi = N3.frac (1685060916545) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1685060916543 : Int) * 1099511627776 = (1685060916543 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G001082P02AtanPositive.lo) = q11EdgeS001G001082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1685060916545 : Int) * 1099511627776 = (1685060916545 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G001082P02AtanPositive.hi) = q11EdgeS001G001082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G001082P02 : EV := ⟨⟨((-310612910857 : Rat) / 549755813888), ((-621225821711 : Rat) / 1099511627776)⟩, ⟨((1417465971613 : Rat) / 2199023255552), ((1417465971615 : Rat) / 2199023255552)⟩, ⟨((1685060916543 : Rat) / 1099511627776), ((1685060916545 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G001082P02AtU_exact : edge q11EdgeS001G001082P02U q11EdgeS001G001082Y = q11EdgeS001G001082P02 := by
  refine q11Edge082_exact q11EdgeS001G001082P02U q11EdgeS001G001082Y q11EdgeS001G001082P02LogArgument q11EdgeS001G001082P02AtanArgument q11EdgeS001G001082P02LogValue q11EdgeS001G001082P02AtanValue q11EdgeS001G001082P02
    q11EdgeS001G001082P02LogArgument_exact q11EdgeS001G001082P02AtanArgument_exact q11EdgeS001G001082P02LogValue_exact q11EdgeS001G001082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P02U = N3.frac (381148160240271081509) (200202768009426205000) := rfl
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
  have hInt17 : 0 < (200202768009426205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200202768009426204999 rfl
  have hInt18 : (0 : Int) * 200202768009426205000 ≤ (381148160240271081509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381148160240271081509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G001082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40040553601885241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40040553601885240 rfl
  have hInt22 : (0 : Int) * 40040553601885241 ≤ (2916622318000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2916622318000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G001082P02LogValue.lo = N3.frac (1417465971613) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G001082P02LogValue.hi = N3.frac (1417465971615) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1417465971613 : Int) * (2199023255552 : Int) = (1417465971613 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P02LogValue.lo) = N3.frac (1417465971613) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1417465971615 : Int) * (2199023255552 : Int) = (1417465971615 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P02LogValue.hi) = N3.frac (1417465971615) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G001082P02AtanValue.lo = N3.frac (1685060916543) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G001082P02AtanValue.hi = N3.frac (1685060916545) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1417465971613 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-781557283939 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P02LogValue.lo) - (1 : Rat)) = N3.frac (-781557283939) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (381148160240271081509 : Int) * (-781557283939 : Int) * (440250542678610211942600540160000 : Int) = (-297889120895733016113260125583951 : Int) * 200202768009426205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P02LogValue.lo) - (1 : Rat))) = N3.frac (-297889120895733016113260125583951) (440250542678610211942600540160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2916622318000000 : Int) * (1685060916543 : Int) * (343945736467664228080156672 : Int) = (38395986534209759427140625 : Int) * 40040553601885241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G001082Y * q11EdgeS001G001082P02AtanValue.lo) = N3.frac (38395986534209759427140625) (343945736467664228080156672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-297889120895733016113260125583951 : Int) * 343945736467664228080156672 + (38395986534209759427140625 : Int) * 440250542678610211942600540160000) * (440250542678610211942600540160000 : Int) = (-248742258131944524046520125583951 : Int) * 440250542678610211942600540160000 * 343945736467664228080156672 := rfl
  have hBridge57 : ((q11EdgeS001G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P02AtanValue.lo)) = N3.frac (-248742258131944524046520125583951) (440250542678610211942600540160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1417465971615 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-781557283937 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P02LogValue.hi) - (1 : Rat)) = N3.frac (-781557283937) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (381148160240271081509 : Int) * (-781557283937 : Int) * (440250542678610211942600540160000 : Int) = (-297889120894970719792779583420933 : Int) * 200202768009426205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P02LogValue.hi) - (1 : Rat))) = N3.frac (-297889120894970719792779583420933) (440250542678610211942600540160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2916622318000000 : Int) * (1685060916545 : Int) * (343945736467664228080156672 : Int) = (38395986534255331650859375 : Int) * 40040553601885241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G001082Y * q11EdgeS001G001082P02AtanValue.hi) = N3.frac (38395986534255331650859375) (343945736467664228080156672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-297889120894970719792779583420933 : Int) * 343945736467664228080156672 + (38395986534255331650859375 : Int) * 440250542678610211942600540160000) * (440250542678610211942600540160000 : Int) = (-248742258131123895279679583420933 : Int) * 440250542678610211942600540160000 * 343945736467664228080156672 := rfl
  have hBridge77 : ((q11EdgeS001G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P02AtanValue.hi)) = N3.frac (-248742258131123895279679583420933) (440250542678610211942600540160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (440250542678610211942600540160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-621225821714 : Int) * 440250542678610211942600540160000 ≤ (-248742258131944524046520125583951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 221758907034799133802350482817024 rfl
  have hInt80 : (-248742258131944524046520125583951 : Int) * 1099511627776 < ((-621225821714 : Int)+1) * 440250542678610211942600540160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218491635643811078140250057342975 rfl
  have hBridge81 : (rdn ((q11EdgeS001G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P02AtanValue.lo))) = N3.frac (-621225821714) 1099511627776 := root129_rdn_cert (-621225821714 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440250542678610211942600540160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-621225821711 : Int)-1) * 440250542678610211942600540160000 < (-248742258131123895279679583420933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243548692906234796207430531284991 rfl
  have hInt84 : (-248742258131123895279679583420933 : Int) * 1099511627776 ≤ (-621225821711 : Int) * 440250542678610211942600540160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196701849772375415735170008875008 rfl
  have hBridge85 : (rup ((q11EdgeS001G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P02AtanValue.hi))) = N3.frac (-621225821711) 1099511627776 := root129_rup_cert (-621225821711 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G001082P02.g.lo = N3.frac (-310612910857) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-621225821714 : Int) * 549755813888 = (-310612910857 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P02AtanValue.lo))) = q11EdgeS001G001082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G001082P02.g.hi = N3.frac (-621225821711) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-621225821711 : Int) * 1099511627776 = (-621225821711 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P02AtanValue.hi))) = q11EdgeS001G001082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G001082P02.l.lo = N3.frac (1417465971613) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1417465971613 : Int) * 2199023255552 = (1417465971613 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P02LogValue.lo) = q11EdgeS001G001082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G001082P02.l.hi = N3.frac (1417465971615) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1417465971615 : Int) * 2199023255552 = (1417465971615 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P02LogValue.hi) = q11EdgeS001G001082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G001082P02.a.lo = N3.frac (1685060916543) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1685060916543 : Int) * 1099511627776 = (1685060916543 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G001082P02AtanValue.lo = q11EdgeS001G001082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G001082P02.a.hi = N3.frac (1685060916545) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1685060916545 : Int) * 1099511627776 = (1685060916545 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G001082P02AtanValue.hi = q11EdgeS001G001082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G001082P02_exact : edge (q11EdgeS001G001082X - pinnedEdge 2) q11EdgeS001G001082Y = q11EdgeS001G001082P02 := by
  rw [q11EdgeS001G001082P02U_exact]
  exact q11EdgeS001G001082P02AtU_exact

end Li2Lean.P0.Q11Data
end
