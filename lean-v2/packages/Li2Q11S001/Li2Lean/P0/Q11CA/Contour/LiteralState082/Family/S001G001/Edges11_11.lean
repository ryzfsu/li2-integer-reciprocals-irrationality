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
def q11EdgeS001G001082F02U : Rat := ((981756464268549696509 : Rat) / 200202768009426205000)
def q11EdgeS001G001082F02LogArgument : Rat := ((964058422276730489306116907847076006787081 : Rat) / 40081148318636128665559733340702025000000)
def q11EdgeS001G001082F02AtanArgument : Rat := ((981756464268549696509 : Rat) / 14583111590000000000)
theorem q11EdgeS001G001082F02U_exact : q11EdgeS001G001082X + frequencyEdge 2 = q11EdgeS001G001082F02U := by
  have hBridge1 : q11EdgeS001G001082X = N3.frac (481249544244984184009) (200202768009426205000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481249544244984184009 : Int) * 2 + (5 : Int) * 200202768009426205000) * (200202768009426205000 : Int) = (981756464268549696509 : Int) * 200202768009426205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G001082X + frequencyEdge 2) = N3.frac (981756464268549696509) (200202768009426205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G001082F02U = N3.frac (981756464268549696509) (200202768009426205000) := rfl
  have hInt9 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (981756464268549696509 : Int) * 200202768009426205000 = (981756464268549696509 : Int) * 200202768009426205000 := rfl
  have hBridge12 : (q11EdgeS001G001082X + frequencyEdge 2) = q11EdgeS001G001082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G001082F02LogArgument_exact : q11EdgeS001G001082F02U ^ 2 + q11EdgeS001G001082Y ^ 2 = q11EdgeS001G001082F02LogArgument := by
  have hBridge1 : q11EdgeS001G001082F02U = N3.frac (981756464268549696509) (200202768009426205000) := rfl
  have hInt2 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (981756464268549696509 : Int) * (981756464268549696509 : Int) * (40081148318636128665559733340702025000000 : Int) = (963845755133084096978016907847076006787081 : Int) * 200202768009426205000 * 200202768009426205000 := rfl
  have hBridge6 : (q11EdgeS001G001082F02U * q11EdgeS001G001082F02U) = N3.frac (963845755133084096978016907847076006787081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F02U ^ 2) = (q11EdgeS001G001082F02U * q11EdgeS001G001082F02U) := pow_two q11EdgeS001G001082F02U
  have hBridge8 : (q11EdgeS001G001082F02U ^ 2) = N3.frac (963845755133084096978016907847076006787081) (40081148318636128665559733340702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((963845755133084096978016907847076006787081 : Int) * 1603245932745445146622389333628081 + (8506685745855693124000000000000 : Int) * 40081148318636128665559733340702025000000) * (40081148318636128665559733340702025000000 : Int) = (964058422276730489306116907847076006787081 : Int) * 40081148318636128665559733340702025000000 * 1603245932745445146622389333628081 := rfl
  have hBridge21 : ((q11EdgeS001G001082F02U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = N3.frac (964058422276730489306116907847076006787081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G001082F02LogArgument = N3.frac (964058422276730489306116907847076006787081) (40081148318636128665559733340702025000000) := rfl
  have hInt23 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (964058422276730489306116907847076006787081 : Int) * 40081148318636128665559733340702025000000 = (964058422276730489306116907847076006787081 : Int) * 40081148318636128665559733340702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G001082F02U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = q11EdgeS001G001082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G001082F02AtanArgument_exact : q11EdgeS001G001082F02U / q11EdgeS001G001082Y = q11EdgeS001G001082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G001082F02U = N3.frac (981756464268549696509) (200202768009426205000) := rfl
  have hBridge2 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2916622318000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (981756464268549696509 : Int) * 40040553601885241 * (14583111590000000000 : Int) = (981756464268549696509 : Int) * 200202768009426205000 * (2916622318000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G001082F02U / q11EdgeS001G001082Y) = N3.frac (981756464268549696509) (14583111590000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G001082F02AtanArgument = N3.frac (981756464268549696509) (14583111590000000000) := rfl
  have hInt10 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (981756464268549696509 : Int) * 14583111590000000000 = (981756464268549696509 : Int) * 14583111590000000000 := rfl
  have hBridge13 : (q11EdgeS001G001082F02U / q11EdgeS001G001082Y) = q11EdgeS001G001082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G001082F02LogK : Int := 5
def q11EdgeS001G001082F02LogDown : Rat := ((826443266983 : Rat) / 1099511627776)
def q11EdgeS001G001082F02LogUp : Rat := ((103305408373 : Rat) / 137438953472)
def q11EdgeS001G001082F02LogY : Rat := ((-273068360793 : Rat) / 1925954894759)
theorem q11EdgeS001G001082F02LogK_exact : logRed q11EdgeS001G001082F02LogArgument = q11EdgeS001G001082F02LogK := by
  have hBridge1 : q11EdgeS001G001082F02LogArgument = N3.frac (964058422276730489306116907847076006787081) (40081148318636128665559733340702025000000) := rfl
  have hInt2 : (40081148318636128665559733340702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-19119261000740107841463503331372033612679 : Int) * 964058422276730489306116907847076006787081 + (459869174628920263293653787080142418118799 : Int) * 40081148318636128665559733340702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G001082F02LogArgument.num = (964058422276730489306116907847076006787081 : Int) ∧ q11EdgeS001G001082F02LogArgument.den = (40081148318636128665559733340702025000000 : Nat) := N3.canonical hInt2 (-19119261000740107841463503331372033612679) (459869174628920263293653787080142418118799) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 964058422276730489306116907847076006787081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (964058422276730489306116907847076006787081 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 964058422276730489306116907847076006787081 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40081148318636128665559733340702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40081148318636128665559733340702025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40081148318636128665559733340702025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1282596746196356117297911466902464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (964058422276730489306116907847076006787081 : Int) * 1 * (1282596746196356117297911466902464800000000 : Int) = (964058422276730489306116907847076006787081 : Int) * 40081148318636128665559733340702025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G001082F02LogArgument / pow2z (5 : Int)) = N3.frac (964058422276730489306116907847076006787081) (1282596746196356117297911466902464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1282596746196356117297911466902464800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1282596746196356117297911466902464799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (964058422276730489306116907847076006787081 : Int) * 3 ≤ (4 : Int) * 1282596746196356117297911466902464800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2238211717955233001273295144068631179638757 rfl
  have hBridge42 : (q11EdgeS001G001082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1282596746196356117297911466902464800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1282596746196356117297911466902464799999999 rfl
  have hInt45 : (2 : Int) * 1282596746196356117297911466902464800000000 ≤ (964058422276730489306116907847076006787081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326981774437479233322527789736298420361243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G001082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 134 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G001082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G001082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 964058422276730489306116907847076006787081 : Int) - (Nat.log2 40081148318636128665559733340702025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G001082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G001082F02LogDown_exact : rdn (q11EdgeS001G001082F02LogArgument / pow2z q11EdgeS001G001082F02LogK) = q11EdgeS001G001082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G001082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G001082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F02LogArgument = N3.frac (964058422276730489306116907847076006787081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1282596746196356117297911466902464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (964058422276730489306116907847076006787081 : Int) * 1 * (1282596746196356117297911466902464800000000 : Int) = (964058422276730489306116907847076006787081 : Int) * 40081148318636128665559733340702025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F02LogArgument / pow2z q11EdgeS001G001082F02LogK) = N3.frac (964058422276730489306116907847076006787081) (1282596746196356117297911466902464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1282596746196356117297911466902464800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826443266983 : Int) * 1282596746196356117297911466902464800000000 ≤ (964058422276730489306116907847076006787081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 368091834434451111123443177297755757561856 rfl
  have hInt18 : (964058422276730489306116907847076006787081 : Int) * 1099511627776 < ((826443266983 : Int)+1) * 1282596746196356117297911466902464800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 914504911761905006174468289604709042438143 rfl
  have hBridge19 : (rdn (q11EdgeS001G001082F02LogArgument / pow2z q11EdgeS001G001082F02LogK)) = N3.frac (826443266983) 1099511627776 := root129_rdn_cert (826443266983 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082F02LogDown = N3.frac (826443266983) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826443266983 : Int) * 1099511627776 = (826443266983 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G001082F02LogArgument / pow2z q11EdgeS001G001082F02LogK)) = q11EdgeS001G001082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082F02LogUp_exact : rup (q11EdgeS001G001082F02LogArgument / pow2z q11EdgeS001G001082F02LogK) = q11EdgeS001G001082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G001082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G001082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F02LogArgument = N3.frac (964058422276730489306116907847076006787081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1282596746196356117297911466902464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (964058422276730489306116907847076006787081 : Int) * 1 * (1282596746196356117297911466902464800000000 : Int) = (964058422276730489306116907847076006787081 : Int) * 40081148318636128665559733340702025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F02LogArgument / pow2z q11EdgeS001G001082F02LogK) = N3.frac (964058422276730489306116907847076006787081) (1282596746196356117297911466902464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1282596746196356117297911466902464800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826443266984 : Int)-1) * 1282596746196356117297911466902464800000000 < (964058422276730489306116907847076006787081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 368091834434451111123443177297755757561855 rfl
  have hInt18 : (964058422276730489306116907847076006787081 : Int) * 1099511627776 ≤ (826443266984 : Int) * 1282596746196356117297911466902464800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 914504911761905006174468289604709042438144 rfl
  have hBridge19 : (rup (q11EdgeS001G001082F02LogArgument / pow2z q11EdgeS001G001082F02LogK)) = N3.frac (826443266984) 1099511627776 := root129_rup_cert (826443266984 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082F02LogUp = N3.frac (103305408373) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826443266984 : Int) * 137438953472 = (103305408373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G001082F02LogArgument / pow2z q11EdgeS001G001082F02LogK)) = q11EdgeS001G001082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082F02LogY_exact : logCoordinate q11EdgeS001G001082F02LogDown = q11EdgeS001G001082F02LogY := by
  have hBridge1 : q11EdgeS001G001082F02LogDown = N3.frac (826443266983) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((826443266983 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-273068360793 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G001082F02LogDown - (1 : Rat)) = N3.frac (-273068360793) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((826443266983 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1925954894759 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G001082F02LogDown + (1 : Rat)) = N3.frac (1925954894759) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-273068360793 : Int) * 1099511627776 * (1925954894759 : Int) = (-273068360793 : Int) * 1099511627776 * (1925954894759 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G001082F02LogDown - (1 : Rat)) / (q11EdgeS001G001082F02LogDown + (1 : Rat))) = N3.frac (-273068360793) (1925954894759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G001082F02LogDown = ((q11EdgeS001G001082F02LogDown - (1 : Rat)) / (q11EdgeS001G001082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G001082F02LogDown = N3.frac (-273068360793) (1925954894759) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G001082F02LogY = N3.frac (-273068360793) (1925954894759) := rfl
  have hInt23 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-273068360793 : Int) * 1925954894759 = (-273068360793 : Int) * 1925954894759 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G001082F02LogDown = q11EdgeS001G001082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G001082F02LogH0 : Rat := ((38882986420376837812363336182705732241923846566195428690185100238926873847487699028028139438473700549340169785384665355923796 : Rat) / 38621026107813897958557879253712430126993225986599884297546170951932289763382417202403797988161075278631815659609485995842055)
def q11EdgeS001G001082F02LogH1 : Rat := ((10539353904196554030177816887102029452396429697045789816356150639213504070299412172086856438985648727 : Rat) / 31235814799358493751931595387116047393264778100910168755101965974695826963775015654027569097070788965)
def q11EdgeS001G001082F02LogH2 : Rat := ((569585219469012332033622082150189000837658698737750166217312050057579004576 : Rat) / 2806980274470007708393087470722524709421079861994341906950142526779167649255)
def q11EdgeS001G001082F02LogH3 : Rat := ((21964778504380299529056040043447079301104695904305 : Rat) / 151348155542762491742384903342504112563012884448171)
def q11EdgeS001G001082F02LogH4 : Rat := ((41473421790103242598648532 : Rat) / 367220923407968925801140019)
def q11EdgeS001G001082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082F02LogP1 : Rat := ((74566329666176019588849 : Rat) / 3709302256646150765668081)
def q11EdgeS001G001082F02LogP2 : Rat := ((5560137519884841940935607605884526571005144801 : Rat) / 13758923231160226522034991212954919323910262222561)
def q11EdgeS001G001082F02LogP3 : Rat := ((414599047297007447644301845658673446615077975813431307858535729924049 : Rat) / 51036004990363776516237954013136812898565088399897125580911682305075775441)
def q11EdgeS001G001082F02LogP4 : Rat := ((30915129240031161110144652885519336037010847706464233188491867074697742677374041210977329601 : Rat) / 189307968480960568193524820527976044807665321823697992455163430149671678568333428206227691497398721)
def q11EdgeS001G001082F02LogP5 : Rat := ((2305227718584601271789848706819328708757009782293406129631227666617125326547978893165425196269448054887827977219249 : Rat) / 702200474687525417428325077340226002308967745210906987228112199126041632061498494589159963421110459611487557447445199924401)
def q11EdgeS001G001082F02LogP6 : Rat := ((171892370019586218578673304337036898469699545096718601927833209544493975190483555956464169567337325263817856975269977160305605547308554401 : Rat) / 2604673805376436300296062407437448039707519309001417286308329883168885332061106854802885644377214552697630798505541266516302040842432284927458744481)
theorem q11EdgeS001G001082F02LogH6_exact : hsum (q11EdgeS001G001082F02LogY ^ 2) 6 0 = q11EdgeS001G001082F02LogH6 := by
  have hBridge1 : q11EdgeS001G001082F02LogY = N3.frac (-273068360793) (1925954894759) := rfl
  have hInt2 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273068360793 : Int) * (-273068360793 : Int) * (3709302256646150765668081 : Int) = (74566329666176019588849 : Int) * 1925954894759 * 1925954894759 := rfl
  have hBridge6 : (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) = N3.frac (74566329666176019588849) (3709302256646150765668081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F02LogY ^ 2) = (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) := pow_two q11EdgeS001G001082F02LogY
  have hBridge8 : (q11EdgeS001G001082F02LogY ^ 2) = N3.frac (74566329666176019588849) (3709302256646150765668081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G001082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G001082F02LogH5_exact : hsum (q11EdgeS001G001082F02LogY ^ 2) 5 1 = q11EdgeS001G001082F02LogH5 := by
  have hBridge1 : q11EdgeS001G001082F02LogY = N3.frac (-273068360793) (1925954894759) := rfl
  have hInt2 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273068360793 : Int) * (-273068360793 : Int) * (3709302256646150765668081 : Int) = (74566329666176019588849 : Int) * 1925954894759 * 1925954894759 := rfl
  have hBridge6 : (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) = N3.frac (74566329666176019588849) (3709302256646150765668081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F02LogY ^ 2) = (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) := pow_two q11EdgeS001G001082F02LogY
  have hBridge8 : (q11EdgeS001G001082F02LogY ^ 2) = N3.frac (74566329666176019588849) (3709302256646150765668081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74566329666176019588849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3709302256646150765668081 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G001082F02LogY ^ 2) * q11EdgeS001G001082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082F02LogY ^ 2) * q11EdgeS001G001082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082F02LogY ^ 2) * q11EdgeS001G001082F02LogH6)) = q11EdgeS001G001082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F02LogY ^ 2) 5 0 q11EdgeS001G001082F02LogH6 q11EdgeS001G001082F02LogH5 q11EdgeS001G001082F02LogH6_exact hBridge32
theorem q11EdgeS001G001082F02LogH4_exact : hsum (q11EdgeS001G001082F02LogY ^ 2) 4 2 = q11EdgeS001G001082F02LogH4 := by
  have hBridge1 : q11EdgeS001G001082F02LogY = N3.frac (-273068360793) (1925954894759) := rfl
  have hInt2 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273068360793 : Int) * (-273068360793 : Int) * (3709302256646150765668081 : Int) = (74566329666176019588849 : Int) * 1925954894759 * 1925954894759 := rfl
  have hBridge6 : (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) = N3.frac (74566329666176019588849) (3709302256646150765668081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F02LogY ^ 2) = (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) := pow_two q11EdgeS001G001082F02LogY
  have hBridge8 : (q11EdgeS001G001082F02LogY ^ 2) = N3.frac (74566329666176019588849) (3709302256646150765668081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F02LogH4 = N3.frac (41473421790103242598648532) (367220923407968925801140019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40802324823107658422348891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74566329666176019588849 : Int) * (1 : Int) * (40802324823107658422348891 : Int) = (74566329666176019588849 : Int) * 3709302256646150765668081 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G001082F02LogY ^ 2) * q11EdgeS001G001082F02LogH5) = N3.frac (74566329666176019588849) (40802324823107658422348891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40802324823107658422348891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367220923407968925801140019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40802324823107658422348891 + (74566329666176019588849 : Int) * 9) * (367220923407968925801140019 : Int) = (41473421790103242598648532 : Int) * 9 * 40802324823107658422348891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082F02LogY ^ 2) * q11EdgeS001G001082F02LogH5)) = N3.frac (41473421790103242598648532) (367220923407968925801140019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367220923407968925801140019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367220923407968925801140019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41473421790103242598648532 : Int) * 367220923407968925801140019 = (41473421790103242598648532 : Int) * 367220923407968925801140019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082F02LogY ^ 2) * q11EdgeS001G001082F02LogH5)) = q11EdgeS001G001082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F02LogY ^ 2) 4 1 q11EdgeS001G001082F02LogH5 q11EdgeS001G001082F02LogH4 q11EdgeS001G001082F02LogH5_exact hBridge32
theorem q11EdgeS001G001082F02LogH3_exact : hsum (q11EdgeS001G001082F02LogY ^ 2) 3 3 = q11EdgeS001G001082F02LogH3 := by
  have hBridge1 : q11EdgeS001G001082F02LogY = N3.frac (-273068360793) (1925954894759) := rfl
  have hInt2 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273068360793 : Int) * (-273068360793 : Int) * (3709302256646150765668081 : Int) = (74566329666176019588849 : Int) * 1925954894759 * 1925954894759 := rfl
  have hBridge6 : (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) = N3.frac (74566329666176019588849) (3709302256646150765668081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F02LogY ^ 2) = (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) := pow_two q11EdgeS001G001082F02LogY
  have hBridge8 : (q11EdgeS001G001082F02LogY ^ 2) = N3.frac (74566329666176019588849) (3709302256646150765668081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F02LogH3 = N3.frac (21964778504380299529056040043447079301104695904305) (151348155542762491742384903342504112563012884448171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F02LogH4 = N3.frac (41473421790103242598648532) (367220923407968925801140019) := rfl
  have hInt19 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367220923407968925801140019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151348155542762491742384903342504112563012884448171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74566329666176019588849 : Int) * (41473421790103242598648532 : Int) * (151348155542762491742384903342504112563012884448171 : Int) = (343613426842800708715339565946491792102855268852 : Int) * 3709302256646150765668081 * 367220923407968925801140019 := rfl
  have hBridge23 : ((q11EdgeS001G001082F02LogY ^ 2) * q11EdgeS001G001082F02LogH4) = N3.frac (343613426842800708715339565946491792102855268852) (151348155542762491742384903342504112563012884448171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151348155542762491742384903342504112563012884448171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (151348155542762491742384903342504112563012884448171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 151348155542762491742384903342504112563012884448171 + (343613426842800708715339565946491792102855268852 : Int) * 7) * (151348155542762491742384903342504112563012884448171 : Int) = (21964778504380299529056040043447079301104695904305 : Int) * 7 * 151348155542762491742384903342504112563012884448171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082F02LogY ^ 2) * q11EdgeS001G001082F02LogH4)) = N3.frac (21964778504380299529056040043447079301104695904305) (151348155542762491742384903342504112563012884448171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (151348155542762491742384903342504112563012884448171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (151348155542762491742384903342504112563012884448171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21964778504380299529056040043447079301104695904305 : Int) * 151348155542762491742384903342504112563012884448171 = (21964778504380299529056040043447079301104695904305 : Int) * 151348155542762491742384903342504112563012884448171 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082F02LogY ^ 2) * q11EdgeS001G001082F02LogH4)) = q11EdgeS001G001082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F02LogY ^ 2) 3 2 q11EdgeS001G001082F02LogH4 q11EdgeS001G001082F02LogH3 q11EdgeS001G001082F02LogH4_exact hBridge32
theorem q11EdgeS001G001082F02LogH2_exact : hsum (q11EdgeS001G001082F02LogY ^ 2) 2 4 = q11EdgeS001G001082F02LogH2 := by
  have hBridge1 : q11EdgeS001G001082F02LogY = N3.frac (-273068360793) (1925954894759) := rfl
  have hInt2 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273068360793 : Int) * (-273068360793 : Int) * (3709302256646150765668081 : Int) = (74566329666176019588849 : Int) * 1925954894759 * 1925954894759 := rfl
  have hBridge6 : (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) = N3.frac (74566329666176019588849) (3709302256646150765668081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F02LogY ^ 2) = (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) := pow_two q11EdgeS001G001082F02LogY
  have hBridge8 : (q11EdgeS001G001082F02LogY ^ 2) = N3.frac (74566329666176019588849) (3709302256646150765668081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F02LogH2 = N3.frac (569585219469012332033622082150189000837658698737750166217312050057579004576) (2806980274470007708393087470722524709421079861994341906950142526779167649255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F02LogH3 = N3.frac (21964778504380299529056040043447079301104695904305) (151348155542762491742384903342504112563012884448171) := rfl
  have hInt19 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (151348155542762491742384903342504112563012884448171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (561396054894001541678617494144504941884215972398868381390028505355833529851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74566329666176019588849 : Int) * (21964778504380299529056040043447079301104695904305 : Int) * (561396054894001541678617494144504941884215972398868381390028505355833529851 : Int) = (1637832915002158071000917601136811790688545267776356965456708940349094945 : Int) * 3709302256646150765668081 * 151348155542762491742384903342504112563012884448171 := rfl
  have hBridge23 : ((q11EdgeS001G001082F02LogY ^ 2) * q11EdgeS001G001082F02LogH3) = N3.frac (1637832915002158071000917601136811790688545267776356965456708940349094945) (561396054894001541678617494144504941884215972398868381390028505355833529851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (561396054894001541678617494144504941884215972398868381390028505355833529851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2806980274470007708393087470722524709421079861994341906950142526779167649255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 561396054894001541678617494144504941884215972398868381390028505355833529851 + (1637832915002158071000917601136811790688545267776356965456708940349094945 : Int) * 5) * (2806980274470007708393087470722524709421079861994341906950142526779167649255 : Int) = (569585219469012332033622082150189000837658698737750166217312050057579004576 : Int) * 5 * 561396054894001541678617494144504941884215972398868381390028505355833529851 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082F02LogY ^ 2) * q11EdgeS001G001082F02LogH3)) = N3.frac (569585219469012332033622082150189000837658698737750166217312050057579004576) (2806980274470007708393087470722524709421079861994341906950142526779167649255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2806980274470007708393087470722524709421079861994341906950142526779167649255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2806980274470007708393087470722524709421079861994341906950142526779167649255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (569585219469012332033622082150189000837658698737750166217312050057579004576 : Int) * 2806980274470007708393087470722524709421079861994341906950142526779167649255 = (569585219469012332033622082150189000837658698737750166217312050057579004576 : Int) * 2806980274470007708393087470722524709421079861994341906950142526779167649255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082F02LogY ^ 2) * q11EdgeS001G001082F02LogH3)) = q11EdgeS001G001082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F02LogY ^ 2) 2 3 q11EdgeS001G001082F02LogH3 q11EdgeS001G001082F02LogH2 q11EdgeS001G001082F02LogH3_exact hBridge32
theorem q11EdgeS001G001082F02LogH1_exact : hsum (q11EdgeS001G001082F02LogY ^ 2) 1 5 = q11EdgeS001G001082F02LogH1 := by
  have hBridge1 : q11EdgeS001G001082F02LogY = N3.frac (-273068360793) (1925954894759) := rfl
  have hInt2 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273068360793 : Int) * (-273068360793 : Int) * (3709302256646150765668081 : Int) = (74566329666176019588849 : Int) * 1925954894759 * 1925954894759 := rfl
  have hBridge6 : (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) = N3.frac (74566329666176019588849) (3709302256646150765668081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F02LogY ^ 2) = (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) := pow_two q11EdgeS001G001082F02LogY
  have hBridge8 : (q11EdgeS001G001082F02LogY ^ 2) = N3.frac (74566329666176019588849) (3709302256646150765668081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F02LogH1 = N3.frac (10539353904196554030177816887102029452396429697045789816356150639213504070299412172086856438985648727) (31235814799358493751931595387116047393264778100910168755101965974695826963775015654027569097070788965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F02LogH2 = N3.frac (569585219469012332033622082150189000837658698737750166217312050057579004576) (2806980274470007708393087470722524709421079861994341906950142526779167649255) := rfl
  have hInt19 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2806980274470007708393087470722524709421079861994341906950142526779167649255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10411938266452831250643865129038682464421592700303389585033988658231942321258338551342523032356929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74566329666176019588849 : Int) * (569585219469012332033622082150189000837658698737750166217312050057579004576 : Int) * (10411938266452831250643865129038682464421592700303389585033988658231942321258338551342523032356929655 : Int) = (42471879247907593177983919354448995991612332247466743774053993660520583013691206914777802209573024 : Int) * 3709302256646150765668081 * 2806980274470007708393087470722524709421079861994341906950142526779167649255 := rfl
  have hBridge23 : ((q11EdgeS001G001082F02LogY ^ 2) * q11EdgeS001G001082F02LogH2) = N3.frac (42471879247907593177983919354448995991612332247466743774053993660520583013691206914777802209573024) (10411938266452831250643865129038682464421592700303389585033988658231942321258338551342523032356929655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10411938266452831250643865129038682464421592700303389585033988658231942321258338551342523032356929655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31235814799358493751931595387116047393264778100910168755101965974695826963775015654027569097070788965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10411938266452831250643865129038682464421592700303389585033988658231942321258338551342523032356929655 + (42471879247907593177983919354448995991612332247466743774053993660520583013691206914777802209573024 : Int) * 3) * (31235814799358493751931595387116047393264778100910168755101965974695826963775015654027569097070788965 : Int) = (10539353904196554030177816887102029452396429697045789816356150639213504070299412172086856438985648727 : Int) * 3 * 10411938266452831250643865129038682464421592700303389585033988658231942321258338551342523032356929655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082F02LogY ^ 2) * q11EdgeS001G001082F02LogH2)) = N3.frac (10539353904196554030177816887102029452396429697045789816356150639213504070299412172086856438985648727) (31235814799358493751931595387116047393264778100910168755101965974695826963775015654027569097070788965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31235814799358493751931595387116047393264778100910168755101965974695826963775015654027569097070788965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31235814799358493751931595387116047393264778100910168755101965974695826963775015654027569097070788965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10539353904196554030177816887102029452396429697045789816356150639213504070299412172086856438985648727 : Int) * 31235814799358493751931595387116047393264778100910168755101965974695826963775015654027569097070788965 = (10539353904196554030177816887102029452396429697045789816356150639213504070299412172086856438985648727 : Int) * 31235814799358493751931595387116047393264778100910168755101965974695826963775015654027569097070788965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082F02LogY ^ 2) * q11EdgeS001G001082F02LogH2)) = q11EdgeS001G001082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F02LogY ^ 2) 1 4 q11EdgeS001G001082F02LogH2 q11EdgeS001G001082F02LogH1 q11EdgeS001G001082F02LogH2_exact hBridge32
theorem q11EdgeS001G001082F02LogH0_exact : hsum (q11EdgeS001G001082F02LogY ^ 2) 0 6 = q11EdgeS001G001082F02LogH0 := by
  have hBridge1 : q11EdgeS001G001082F02LogY = N3.frac (-273068360793) (1925954894759) := rfl
  have hInt2 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273068360793 : Int) * (-273068360793 : Int) * (3709302256646150765668081 : Int) = (74566329666176019588849 : Int) * 1925954894759 * 1925954894759 := rfl
  have hBridge6 : (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) = N3.frac (74566329666176019588849) (3709302256646150765668081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F02LogY ^ 2) = (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) := pow_two q11EdgeS001G001082F02LogY
  have hBridge8 : (q11EdgeS001G001082F02LogY ^ 2) = N3.frac (74566329666176019588849) (3709302256646150765668081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F02LogH0 = N3.frac (38882986420376837812363336182705732241923846566195428690185100238926873847487699028028139438473700549340169785384665355923796) (38621026107813897958557879253712430126993225986599884297546170951932289763382417202403797988161075278631815659609485995842055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F02LogH1 = N3.frac (10539353904196554030177816887102029452396429697045789816356150639213504070299412172086856438985648727) (31235814799358493751931595387116047393264778100910168755101965974695826963775015654027569097070788965) := rfl
  have hInt19 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31235814799358493751931595387116047393264778100910168755101965974695826963775015654027569097070788965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38621026107813897958557879253712430126993225986599884297546170951932289763382417202403797988161075278631815659609485995842055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74566329666176019588849 : Int) * (10539353904196554030177816887102029452396429697045789816356150639213504070299412172086856438985648727 : Int) * (38621026107813897958557879253712430126993225986599884297546170951932289763382417202403797988161075278631815659609485995842055 : Int) = (261960312562939853805456928993302114930620579595544392638929286994584084105281825624341450312625270708354125775179360081741 : Int) * 3709302256646150765668081 * 31235814799358493751931595387116047393264778100910168755101965974695826963775015654027569097070788965 := rfl
  have hBridge23 : ((q11EdgeS001G001082F02LogY ^ 2) * q11EdgeS001G001082F02LogH1) = N3.frac (261960312562939853805456928993302114930620579595544392638929286994584084105281825624341450312625270708354125775179360081741) (38621026107813897958557879253712430126993225986599884297546170951932289763382417202403797988161075278631815659609485995842055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38621026107813897958557879253712430126993225986599884297546170951932289763382417202403797988161075278631815659609485995842055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38621026107813897958557879253712430126993225986599884297546170951932289763382417202403797988161075278631815659609485995842055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38621026107813897958557879253712430126993225986599884297546170951932289763382417202403797988161075278631815659609485995842055 + (261960312562939853805456928993302114930620579595544392638929286994584084105281825624341450312625270708354125775179360081741 : Int) * 1) * (38621026107813897958557879253712430126993225986599884297546170951932289763382417202403797988161075278631815659609485995842055 : Int) = (38882986420376837812363336182705732241923846566195428690185100238926873847487699028028139438473700549340169785384665355923796 : Int) * 1 * 38621026107813897958557879253712430126993225986599884297546170951932289763382417202403797988161075278631815659609485995842055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082F02LogY ^ 2) * q11EdgeS001G001082F02LogH1)) = N3.frac (38882986420376837812363336182705732241923846566195428690185100238926873847487699028028139438473700549340169785384665355923796) (38621026107813897958557879253712430126993225986599884297546170951932289763382417202403797988161075278631815659609485995842055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38621026107813897958557879253712430126993225986599884297546170951932289763382417202403797988161075278631815659609485995842055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38621026107813897958557879253712430126993225986599884297546170951932289763382417202403797988161075278631815659609485995842055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38882986420376837812363336182705732241923846566195428690185100238926873847487699028028139438473700549340169785384665355923796 : Int) * 38621026107813897958557879253712430126993225986599884297546170951932289763382417202403797988161075278631815659609485995842055 = (38882986420376837812363336182705732241923846566195428690185100238926873847487699028028139438473700549340169785384665355923796 : Int) * 38621026107813897958557879253712430126993225986599884297546170951932289763382417202403797988161075278631815659609485995842055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082F02LogY ^ 2) * q11EdgeS001G001082F02LogH1)) = q11EdgeS001G001082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F02LogY ^ 2) 0 5 q11EdgeS001G001082F02LogH1 q11EdgeS001G001082F02LogH0 q11EdgeS001G001082F02LogH1_exact hBridge32
theorem q11EdgeS001G001082F02LogP0_exact : (q11EdgeS001G001082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G001082F02LogP0 := by
  have hBridge1 : q11EdgeS001G001082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G001082F02LogP1_exact : (q11EdgeS001G001082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G001082F02LogP1 := by
  have hBridge1 : q11EdgeS001G001082F02LogP1 = N3.frac (74566329666176019588849) (3709302256646150765668081) := rfl
  have hBridge2 : q11EdgeS001G001082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082F02LogY = N3.frac (-273068360793) (1925954894759) := rfl
  have hInt4 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273068360793 : Int) * (-273068360793 : Int) * (3709302256646150765668081 : Int) = (74566329666176019588849 : Int) * 1925954894759 * 1925954894759 := rfl
  have hBridge8 : (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) = N3.frac (74566329666176019588849) (3709302256646150765668081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F02LogY ^ 2) = (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) := pow_two q11EdgeS001G001082F02LogY
  have hBridge10 : (q11EdgeS001G001082F02LogY ^ 2) = N3.frac (74566329666176019588849) (3709302256646150765668081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74566329666176019588849 : Int) * (3709302256646150765668081 : Int) = (74566329666176019588849 : Int) * 1 * 3709302256646150765668081 := rfl
  have hBridge15 : (q11EdgeS001G001082F02LogP0 * (q11EdgeS001G001082F02LogY ^ 2)) = N3.frac (74566329666176019588849) (3709302256646150765668081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74566329666176019588849 : Int) * 3709302256646150765668081 = (74566329666176019588849 : Int) * 3709302256646150765668081 := rfl
  have hBridge19 : (q11EdgeS001G001082F02LogP0 * (q11EdgeS001G001082F02LogY ^ 2)) = q11EdgeS001G001082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F02LogY ^ 2) 0 q11EdgeS001G001082F02LogP0 q11EdgeS001G001082F02LogP1 q11EdgeS001G001082F02LogP0_exact hBridge19
theorem q11EdgeS001G001082F02LogP2_exact : (q11EdgeS001G001082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G001082F02LogP2 := by
  have hBridge1 : q11EdgeS001G001082F02LogP2 = N3.frac (5560137519884841940935607605884526571005144801) (13758923231160226522034991212954919323910262222561) := rfl
  have hBridge2 : q11EdgeS001G001082F02LogP1 = N3.frac (74566329666176019588849) (3709302256646150765668081) := rfl
  have hBridge3 : q11EdgeS001G001082F02LogY = N3.frac (-273068360793) (1925954894759) := rfl
  have hInt4 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273068360793 : Int) * (-273068360793 : Int) * (3709302256646150765668081 : Int) = (74566329666176019588849 : Int) * 1925954894759 * 1925954894759 := rfl
  have hBridge8 : (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) = N3.frac (74566329666176019588849) (3709302256646150765668081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F02LogY ^ 2) = (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) := pow_two q11EdgeS001G001082F02LogY
  have hBridge10 : (q11EdgeS001G001082F02LogY ^ 2) = N3.frac (74566329666176019588849) (3709302256646150765668081) := hBridge9.trans hBridge8
  have hInt11 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13758923231160226522034991212954919323910262222561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74566329666176019588849 : Int) * (74566329666176019588849 : Int) * (13758923231160226522034991212954919323910262222561 : Int) = (5560137519884841940935607605884526571005144801 : Int) * 3709302256646150765668081 * 3709302256646150765668081 := rfl
  have hBridge15 : (q11EdgeS001G001082F02LogP1 * (q11EdgeS001G001082F02LogY ^ 2)) = N3.frac (5560137519884841940935607605884526571005144801) (13758923231160226522034991212954919323910262222561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13758923231160226522034991212954919323910262222561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13758923231160226522034991212954919323910262222561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5560137519884841940935607605884526571005144801 : Int) * 13758923231160226522034991212954919323910262222561 = (5560137519884841940935607605884526571005144801 : Int) * 13758923231160226522034991212954919323910262222561 := rfl
  have hBridge19 : (q11EdgeS001G001082F02LogP1 * (q11EdgeS001G001082F02LogY ^ 2)) = q11EdgeS001G001082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F02LogY ^ 2) 1 q11EdgeS001G001082F02LogP1 q11EdgeS001G001082F02LogP2 q11EdgeS001G001082F02LogP1_exact hBridge19
theorem q11EdgeS001G001082F02LogP3_exact : (q11EdgeS001G001082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G001082F02LogP3 := by
  have hBridge1 : q11EdgeS001G001082F02LogP3 = N3.frac (414599047297007447644301845658673446615077975813431307858535729924049) (51036004990363776516237954013136812898565088399897125580911682305075775441) := rfl
  have hBridge2 : q11EdgeS001G001082F02LogP2 = N3.frac (5560137519884841940935607605884526571005144801) (13758923231160226522034991212954919323910262222561) := rfl
  have hBridge3 : q11EdgeS001G001082F02LogY = N3.frac (-273068360793) (1925954894759) := rfl
  have hInt4 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273068360793 : Int) * (-273068360793 : Int) * (3709302256646150765668081 : Int) = (74566329666176019588849 : Int) * 1925954894759 * 1925954894759 := rfl
  have hBridge8 : (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) = N3.frac (74566329666176019588849) (3709302256646150765668081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F02LogY ^ 2) = (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) := pow_two q11EdgeS001G001082F02LogY
  have hBridge10 : (q11EdgeS001G001082F02LogY ^ 2) = N3.frac (74566329666176019588849) (3709302256646150765668081) := hBridge9.trans hBridge8
  have hInt11 : (13758923231160226522034991212954919323910262222561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51036004990363776516237954013136812898565088399897125580911682305075775441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5560137519884841940935607605884526571005144801 : Int) * (74566329666176019588849 : Int) * (51036004990363776516237954013136812898565088399897125580911682305075775441 : Int) = (414599047297007447644301845658673446615077975813431307858535729924049 : Int) * 13758923231160226522034991212954919323910262222561 * 3709302256646150765668081 := rfl
  have hBridge15 : (q11EdgeS001G001082F02LogP2 * (q11EdgeS001G001082F02LogY ^ 2)) = N3.frac (414599047297007447644301845658673446615077975813431307858535729924049) (51036004990363776516237954013136812898565088399897125580911682305075775441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51036004990363776516237954013136812898565088399897125580911682305075775441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51036004990363776516237954013136812898565088399897125580911682305075775441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (414599047297007447644301845658673446615077975813431307858535729924049 : Int) * 51036004990363776516237954013136812898565088399897125580911682305075775441 = (414599047297007447644301845658673446615077975813431307858535729924049 : Int) * 51036004990363776516237954013136812898565088399897125580911682305075775441 := rfl
  have hBridge19 : (q11EdgeS001G001082F02LogP2 * (q11EdgeS001G001082F02LogY ^ 2)) = q11EdgeS001G001082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F02LogY ^ 2) 2 q11EdgeS001G001082F02LogP2 q11EdgeS001G001082F02LogP3 q11EdgeS001G001082F02LogP2_exact hBridge19
theorem q11EdgeS001G001082F02LogP4_exact : (q11EdgeS001G001082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G001082F02LogP4 := by
  have hBridge1 : q11EdgeS001G001082F02LogP4 = N3.frac (30915129240031161110144652885519336037010847706464233188491867074697742677374041210977329601) (189307968480960568193524820527976044807665321823697992455163430149671678568333428206227691497398721) := rfl
  have hBridge2 : q11EdgeS001G001082F02LogP3 = N3.frac (414599047297007447644301845658673446615077975813431307858535729924049) (51036004990363776516237954013136812898565088399897125580911682305075775441) := rfl
  have hBridge3 : q11EdgeS001G001082F02LogY = N3.frac (-273068360793) (1925954894759) := rfl
  have hInt4 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273068360793 : Int) * (-273068360793 : Int) * (3709302256646150765668081 : Int) = (74566329666176019588849 : Int) * 1925954894759 * 1925954894759 := rfl
  have hBridge8 : (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) = N3.frac (74566329666176019588849) (3709302256646150765668081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F02LogY ^ 2) = (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) := pow_two q11EdgeS001G001082F02LogY
  have hBridge10 : (q11EdgeS001G001082F02LogY ^ 2) = N3.frac (74566329666176019588849) (3709302256646150765668081) := hBridge9.trans hBridge8
  have hInt11 : (51036004990363776516237954013136812898565088399897125580911682305075775441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189307968480960568193524820527976044807665321823697992455163430149671678568333428206227691497398721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (414599047297007447644301845658673446615077975813431307858535729924049 : Int) * (74566329666176019588849 : Int) * (189307968480960568193524820527976044807665321823697992455163430149671678568333428206227691497398721 : Int) = (30915129240031161110144652885519336037010847706464233188491867074697742677374041210977329601 : Int) * 51036004990363776516237954013136812898565088399897125580911682305075775441 * 3709302256646150765668081 := rfl
  have hBridge15 : (q11EdgeS001G001082F02LogP3 * (q11EdgeS001G001082F02LogY ^ 2)) = N3.frac (30915129240031161110144652885519336037010847706464233188491867074697742677374041210977329601) (189307968480960568193524820527976044807665321823697992455163430149671678568333428206227691497398721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189307968480960568193524820527976044807665321823697992455163430149671678568333428206227691497398721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189307968480960568193524820527976044807665321823697992455163430149671678568333428206227691497398721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30915129240031161110144652885519336037010847706464233188491867074697742677374041210977329601 : Int) * 189307968480960568193524820527976044807665321823697992455163430149671678568333428206227691497398721 = (30915129240031161110144652885519336037010847706464233188491867074697742677374041210977329601 : Int) * 189307968480960568193524820527976044807665321823697992455163430149671678568333428206227691497398721 := rfl
  have hBridge19 : (q11EdgeS001G001082F02LogP3 * (q11EdgeS001G001082F02LogY ^ 2)) = q11EdgeS001G001082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F02LogY ^ 2) 3 q11EdgeS001G001082F02LogP3 q11EdgeS001G001082F02LogP4 q11EdgeS001G001082F02LogP3_exact hBridge19
theorem q11EdgeS001G001082F02LogP5_exact : (q11EdgeS001G001082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G001082F02LogP5 := by
  have hBridge1 : q11EdgeS001G001082F02LogP5 = N3.frac (2305227718584601271789848706819328708757009782293406129631227666617125326547978893165425196269448054887827977219249) (702200474687525417428325077340226002308967745210906987228112199126041632061498494589159963421110459611487557447445199924401) := rfl
  have hBridge2 : q11EdgeS001G001082F02LogP4 = N3.frac (30915129240031161110144652885519336037010847706464233188491867074697742677374041210977329601) (189307968480960568193524820527976044807665321823697992455163430149671678568333428206227691497398721) := rfl
  have hBridge3 : q11EdgeS001G001082F02LogY = N3.frac (-273068360793) (1925954894759) := rfl
  have hInt4 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273068360793 : Int) * (-273068360793 : Int) * (3709302256646150765668081 : Int) = (74566329666176019588849 : Int) * 1925954894759 * 1925954894759 := rfl
  have hBridge8 : (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) = N3.frac (74566329666176019588849) (3709302256646150765668081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F02LogY ^ 2) = (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) := pow_two q11EdgeS001G001082F02LogY
  have hBridge10 : (q11EdgeS001G001082F02LogY ^ 2) = N3.frac (74566329666176019588849) (3709302256646150765668081) := hBridge9.trans hBridge8
  have hInt11 : (189307968480960568193524820527976044807665321823697992455163430149671678568333428206227691497398721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (702200474687525417428325077340226002308967745210906987228112199126041632061498494589159963421110459611487557447445199924401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30915129240031161110144652885519336037010847706464233188491867074697742677374041210977329601 : Int) * (74566329666176019588849 : Int) * (702200474687525417428325077340226002308967745210906987228112199126041632061498494589159963421110459611487557447445199924401 : Int) = (2305227718584601271789848706819328708757009782293406129631227666617125326547978893165425196269448054887827977219249 : Int) * 189307968480960568193524820527976044807665321823697992455163430149671678568333428206227691497398721 * 3709302256646150765668081 := rfl
  have hBridge15 : (q11EdgeS001G001082F02LogP4 * (q11EdgeS001G001082F02LogY ^ 2)) = N3.frac (2305227718584601271789848706819328708757009782293406129631227666617125326547978893165425196269448054887827977219249) (702200474687525417428325077340226002308967745210906987228112199126041632061498494589159963421110459611487557447445199924401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (702200474687525417428325077340226002308967745210906987228112199126041632061498494589159963421110459611487557447445199924401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (702200474687525417428325077340226002308967745210906987228112199126041632061498494589159963421110459611487557447445199924401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2305227718584601271789848706819328708757009782293406129631227666617125326547978893165425196269448054887827977219249 : Int) * 702200474687525417428325077340226002308967745210906987228112199126041632061498494589159963421110459611487557447445199924401 = (2305227718584601271789848706819328708757009782293406129631227666617125326547978893165425196269448054887827977219249 : Int) * 702200474687525417428325077340226002308967745210906987228112199126041632061498494589159963421110459611487557447445199924401 := rfl
  have hBridge19 : (q11EdgeS001G001082F02LogP4 * (q11EdgeS001G001082F02LogY ^ 2)) = q11EdgeS001G001082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F02LogY ^ 2) 4 q11EdgeS001G001082F02LogP4 q11EdgeS001G001082F02LogP5 q11EdgeS001G001082F02LogP4_exact hBridge19
theorem q11EdgeS001G001082F02LogP6_exact : (q11EdgeS001G001082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G001082F02LogP6 := by
  have hBridge1 : q11EdgeS001G001082F02LogP6 = N3.frac (171892370019586218578673304337036898469699545096718601927833209544493975190483555956464169567337325263817856975269977160305605547308554401) (2604673805376436300296062407437448039707519309001417286308329883168885332061106854802885644377214552697630798505541266516302040842432284927458744481) := rfl
  have hBridge2 : q11EdgeS001G001082F02LogP5 = N3.frac (2305227718584601271789848706819328708757009782293406129631227666617125326547978893165425196269448054887827977219249) (702200474687525417428325077340226002308967745210906987228112199126041632061498494589159963421110459611487557447445199924401) := rfl
  have hBridge3 : q11EdgeS001G001082F02LogY = N3.frac (-273068360793) (1925954894759) := rfl
  have hInt4 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273068360793 : Int) * (-273068360793 : Int) * (3709302256646150765668081 : Int) = (74566329666176019588849 : Int) * 1925954894759 * 1925954894759 := rfl
  have hBridge8 : (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) = N3.frac (74566329666176019588849) (3709302256646150765668081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F02LogY ^ 2) = (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) := pow_two q11EdgeS001G001082F02LogY
  have hBridge10 : (q11EdgeS001G001082F02LogY ^ 2) = N3.frac (74566329666176019588849) (3709302256646150765668081) := hBridge9.trans hBridge8
  have hInt11 : (702200474687525417428325077340226002308967745210906987228112199126041632061498494589159963421110459611487557447445199924401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2604673805376436300296062407437448039707519309001417286308329883168885332061106854802885644377214552697630798505541266516302040842432284927458744481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2305227718584601271789848706819328708757009782293406129631227666617125326547978893165425196269448054887827977219249 : Int) * (74566329666176019588849 : Int) * (2604673805376436300296062407437448039707519309001417286308329883168885332061106854802885644377214552697630798505541266516302040842432284927458744481 : Int) = (171892370019586218578673304337036898469699545096718601927833209544493975190483555956464169567337325263817856975269977160305605547308554401 : Int) * 702200474687525417428325077340226002308967745210906987228112199126041632061498494589159963421110459611487557447445199924401 * 3709302256646150765668081 := rfl
  have hBridge15 : (q11EdgeS001G001082F02LogP5 * (q11EdgeS001G001082F02LogY ^ 2)) = N3.frac (171892370019586218578673304337036898469699545096718601927833209544493975190483555956464169567337325263817856975269977160305605547308554401) (2604673805376436300296062407437448039707519309001417286308329883168885332061106854802885644377214552697630798505541266516302040842432284927458744481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2604673805376436300296062407437448039707519309001417286308329883168885332061106854802885644377214552697630798505541266516302040842432284927458744481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2604673805376436300296062407437448039707519309001417286308329883168885332061106854802885644377214552697630798505541266516302040842432284927458744481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171892370019586218578673304337036898469699545096718601927833209544493975190483555956464169567337325263817856975269977160305605547308554401 : Int) * 2604673805376436300296062407437448039707519309001417286308329883168885332061106854802885644377214552697630798505541266516302040842432284927458744481 = (171892370019586218578673304337036898469699545096718601927833209544493975190483555956464169567337325263817856975269977160305605547308554401 : Int) * 2604673805376436300296062407437448039707519309001417286308329883168885332061106854802885644377214552697630798505541266516302040842432284927458744481 := rfl
  have hBridge19 : (q11EdgeS001G001082F02LogP5 * (q11EdgeS001G001082F02LogY ^ 2)) = q11EdgeS001G001082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F02LogY ^ 2) 5 q11EdgeS001G001082F02LogP5 q11EdgeS001G001082F02LogP6 q11EdgeS001G001082F02LogP5_exact hBridge19
def q11EdgeS001G001082F02LogPositive : QI := ⟨((874179306253 : Rat) / 274877906944), ((109272413283 : Rat) / 34359738368)⟩
theorem q11EdgeS001G001082F02LogPositive_exact : logPos q11EdgeS001G001082F02LogArgument q11EdgeS001G001082F02LogK = q11EdgeS001G001082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G001082F02LogArgument q11EdgeS001G001082F02LogK q11EdgeS001G001082F02LogDown q11EdgeS001G001082F02LogUp q11EdgeS001G001082F02LogY q11EdgeS001G001082F02LogH0 q11EdgeS001G001082F02LogP6 q11EdgeS001G001082F02LogPositive
    q11EdgeS001G001082F02LogDown_exact q11EdgeS001G001082F02LogUp_exact q11EdgeS001G001082F02LogY_exact q11EdgeS001G001082F02LogH0_exact q11EdgeS001G001082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F02LogDown = N3.frac (826443266983) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G001082F02LogUp = N3.frac (103305408373) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G001082F02LogY = N3.frac (-273068360793) (1925954894759) := rfl
  have hBridge7 : q11EdgeS001G001082F02LogH0 = N3.frac (38882986420376837812363336182705732241923846566195428690185100238926873847487699028028139438473700549340169785384665355923796) (38621026107813897958557879253712430126993225986599884297546170951932289763382417202403797988161075278631815659609485995842055) := rfl
  have hBridge8 : q11EdgeS001G001082F02LogP6 = N3.frac (171892370019586218578673304337036898469699545096718601927833209544493975190483555956464169567337325263817856975269977160305605547308554401) (2604673805376436300296062407437448039707519309001417286308329883168885332061106854802885644377214552697630798505541266516302040842432284927458744481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (826443266983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826443266982 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G001082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1925954894759 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1925954894758 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-273068360793 : Int) * 1 < (0 : Int) * 1925954894759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273068360792 rfl
  have hBridge16 : q11EdgeS001G001082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G001082F02LogY) = N3.frac (273068360793) (1925954894759) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-273068360793) (1925954894759))
  have hInt18 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (38621026107813897958557879253712430126993225986599884297546170951932289763382417202403797988161075278631815659609485995842055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (74382354272959307230331905281493952825283379560127884106522112317672175978929076334926637956110659666197615130212275768160069349111289745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-273068360793 : Int) * (38882986420376837812363336182705732241923846566195428690185100238926873847487699028028139438473700549340169785384665355923796 : Int) * (74382354272959307230331905281493952825283379560127884106522112317672175978929076334926637956110659666197615130212275768160069349111289745 : Int) = (-10617713364548781914766876320744240258786913694568227478918768369996154090929367054814983399541648886849063781043297177700966885942130228 : Int) * 1925954894759 * 38621026107813897958557879253712430126993225986599884297546170951932289763382417202403797988161075278631815659609485995842055 := rfl
  have hBridge22 : (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogH0) = N3.frac (-10617713364548781914766876320744240258786913694568227478918768369996154090929367054814983399541648886849063781043297177700966885942130228) (74382354272959307230331905281493952825283379560127884106522112317672175978929076334926637956110659666197615130212275768160069349111289745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (74382354272959307230331905281493952825283379560127884106522112317672175978929076334926637956110659666197615130212275768160069349111289745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74382354272959307230331905281493952825283379560127884106522112317672175978929076334926637956110659666197615130212275768160069349111289745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10617713364548781914766876320744240258786913694568227478918768369996154090929367054814983399541648886849063781043297177700966885942130228 : Int) * (74382354272959307230331905281493952825283379560127884106522112317672175978929076334926637956110659666197615130212275768160069349111289745 : Int) = (-21235426729097563829533752641488480517573827389136454957837536739992308181858734109629966799083297773698127562086594355401933771884260456 : Int) * 1 * 74382354272959307230331905281493952825283379560127884106522112317672175978929076334926637956110659666197615130212275768160069349111289745 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogH0)) = N3.frac (-21235426729097563829533752641488480517573827389136454957837536739992308181858734109629966799083297773698127562086594355401933771884260456) (74382354272959307230331905281493952825283379560127884106522112317672175978929076334926637956110659666197615130212275768160069349111289745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2604673805376436300296062407437448039707519309001417286308329883168885332061106854802885644377214552697630798505541266516302040842432284927458744481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5016484264715298423115170194458286418190426203908785031033802851763585315133087821098945114906030153938328784084376864431736067628543591019047708176218627075079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273068360793 : Int) * (171892370019586218578673304337036898469699545096718601927833209544493975190483555956464169567337325263817856975269977160305605547308554401 : Int) * (5016484264715298423115170194458286418190426203908785031033802851763585315133087821098945114906030153938328784084376864431736067628543591019047708176218627075079 : Int) = (46938367714072226011411721523983483463877624958778729271624104212623052003929754558053362055990799443475808477159093801791200693732794563267535999993 : Int) * 1925954894759 * 2604673805376436300296062407437448039707519309001417286308329883168885332061106854802885644377214552697630798505541266516302040842432284927458744481 := rfl
  have hBridge32 : ((-q11EdgeS001G001082F02LogY) * q11EdgeS001G001082F02LogP6) = N3.frac (46938367714072226011411721523983483463877624958778729271624104212623052003929754558053362055990799443475808477159093801791200693732794563267535999993) (5016484264715298423115170194458286418190426203908785031033802851763585315133087821098945114906030153938328784084376864431736067628543591019047708176218627075079) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1925954894759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-273068360793 : Int) * (-273068360793 : Int) * (3709302256646150765668081 : Int) = (74566329666176019588849 : Int) * 1925954894759 * 1925954894759 := rfl
  have hBridge37 : (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) = N3.frac (74566329666176019588849) (3709302256646150765668081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G001082F02LogY ^ 2) = (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogY) := pow_two q11EdgeS001G001082F02LogY
  have hBridge39 : (q11EdgeS001G001082F02LogY ^ 2) = N3.frac (74566329666176019588849) (3709302256646150765668081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3709302256646150765668081 - (74566329666176019588849 : Int) * 1) * (3709302256646150765668081 : Int) = (3634735926979974746079232 : Int) * 1 * 3709302256646150765668081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G001082F02LogY ^ 2)) = N3.frac (3634735926979974746079232) (3709302256646150765668081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5016484264715298423115170194458286418190426203908785031033802851763585315133087821098945114906030153938328784084376864431736067628543591019047708176218627075079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3709302256646150765668081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4915640280168684237592321954469287227094699150139041611800929095246630530847817358725934260617590499202364541129395258190151859924506161631771981422864826892288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3634735926979974746079232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (46938367714072226011411721523983483463877624958778729271624104212623052003929754558053362055990799443475808477159093801791200693732794563267535999993 : Int) * 3709302256646150765668081 * (4915640280168684237592321954469287227094699150139041611800929095246630530847817358725934260617590499202364541129395258190151859924506161631771981422864826892288 : Int) = (46938367714072226011411721523983483463877624958778729271624104212623052003929754558053362055990799443475808477159093801791200693732794563267535999993 : Int) * 5016484264715298423115170194458286418190426203908785031033802851763585315133087821098945114906030153938328784084376864431736067628543591019047708176218627075079 * (3634735926979974746079232 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G001082F02LogY) * q11EdgeS001G001082F02LogP6) / ((1 : Rat) - (q11EdgeS001G001082F02LogY ^ 2))) = N3.frac (46938367714072226011411721523983483463877624958778729271624104212623052003929754558053362055990799443475808477159093801791200693732794563267535999993) (4915640280168684237592321954469287227094699150139041611800929095246630530847817358725934260617590499202364541129395258190151859924506161631771981422864826892288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4915640280168684237592321954469287227094699150139041611800929095246630530847817358725934260617590499202364541129395258190151859924506161631771981422864826892288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2457820140084342118796160977234643613547349575069520805900464547623315265423908679362967130308795249601182270564697629095075929962253080815885990711432413446144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (46938367714072226011411721523983483463877624958778729271624104212623052003929754558053362055990799443475808477159093801791200693732794563267535999993 : Int) * (2457820140084342118796160977234643613547349575069520805900464547623315265423908679362967130308795249601182270564697629095075929962253080815885990711432413446144 : Int) = (46938367714072226011411721523983483463877624958778729271624104212623052003929754558053362055990799443475808477159093801791200693732794563267535999993 : Int) * 1 * 4915640280168684237592321954469287227094699150139041611800929095246630530847817358725934260617590499202364541129395258190151859924506161631771981422864826892288 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G001082F02LogY) * q11EdgeS001G001082F02LogP6) / ((1 : Rat) - (q11EdgeS001G001082F02LogY ^ 2)))) = N3.frac (46938367714072226011411721523983483463877624958778729271624104212623052003929754558053362055990799443475808477159093801791200693732794563267535999993) (2457820140084342118796160977234643613547349575069520805900464547623315265423908679362967130308795249601182270564697629095075929962253080815885990711432413446144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G001082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G001082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G001082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G001082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((103305408373 : Int) * 1099511627776 - (826443266983 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G001082F02LogUp - q11EdgeS001G001082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826443266983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (826443266983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (826443266983 : Int) = (1 : Int) * 1099511627776 * (826443266983 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G001082F02LogUp - q11EdgeS001G001082F02LogDown) / q11EdgeS001G001082F02LogDown) = N3.frac (1) (826443266983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (74382354272959307230331905281493952825283379560127884106522112317672175978929076334926637956110659666197615130212275768160069349111289745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2457820140084342118796160977234643613547349575069520805900464547623315265423908679362967130308795249601182270564697629095075929962253080815885990711432413446144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (135180107704638816533788853747905398745104226628823644324525550119282339598314977364963192166983738728065024881058369600229176147923919444873729489128782739537920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-21235426729097563829533752641488480517573827389136454957837536739992308181858734109629966799083297773698127562086594355401933771884260456 : Int) * 2457820140084342118796160977234643613547349575069520805900464547623315265423908679362967130308795249601182270564697629095075929962253080815885990711432413446144 - (46938367714072226011411721523983483463877624958778729271624104212623052003929754558053362055990799443475808477159093801791200693732794563267535999993 : Int) * 74382354272959307230331905281493952825283379560127884106522112317672175978929076334926637956110659666197615130212275768160069349111289745) * (135180107704638816533788853747905398745104226628823644324525550119282339598314977364963192166983738728065024881058369600229176147923919444873729489128782739537920 : Int) = (-38592584231082493587781968335268426170312984498034684508641910189208477675456616004519870610516175099834839682838217423296390372588365544826627878169903430224511 : Int) * 74382354272959307230331905281493952825283379560127884106522112317672175978929076334926637956110659666197615130212275768160069349111289745 * 2457820140084342118796160977234643613547349575069520805900464547623315265423908679362967130308795249601182270564697629095075929962253080815885990711432413446144 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082F02LogY) * q11EdgeS001G001082F02LogP6) / ((1 : Rat) - (q11EdgeS001G001082F02LogY ^ 2))))) = N3.frac (-38592584231082493587781968335268426170312984498034684508641910189208477675456616004519870610516175099834839682838217423296390372588365544826627878169903430224511) (135180107704638816533788853747905398745104226628823644324525550119282339598314977364963192166983738728065024881058369600229176147923919444873729489128782739537920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G001082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (135180107704638816533788853747905398745104226628823644324525550119282339598314977364963192166983738728065024881058369600229176147923919444873729489128782739537920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2578355936138893442798401904066188788320621998383019339075575830827376167265224025058044284190821432648945329304854766850074313124159230134462919027877478400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-38592584231082493587781968335268426170312984498034684508641910189208477675456616004519870610516175099834839682838217423296390372588365544826627878169903430224511 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 135180107704638816533788853747905398745104226628823644324525550119282339598314977364963192166983738728065024881058369600229176147923919444873729489128782739537920) * (2578355936138893442798401904066188788320621998383019339075575830827376167265224025058044284190821432648945329304854766850074313124159230134462919027877478400000000000000000000 : Int) = (8199805610374797546107682494543120189676149865170977456353249950152352991537735654425262911290101867485602496153035850320561896741574014764434882314079195021005166999504998589 : Int) * 135180107704638816533788853747905398745104226628823644324525550119282339598314977364963192166983738728065024881058369600229176147923919444873729489128782739537920 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082F02LogY) * q11EdgeS001G001082F02LogP6) / ((1 : Rat) - (q11EdgeS001G001082F02LogY ^ 2))))) + ((q11EdgeS001G001082F02LogK : Rat) * L2.lo)) = N3.frac (8199805610374797546107682494543120189676149865170977456353249950152352991537735654425262911290101867485602496153035850320561896741574014764434882314079195021005166999504998589) (2578355936138893442798401904066188788320621998383019339075575830827376167265224025058044284190821432648945329304854766850074313124159230134462919027877478400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (74382354272959307230331905281493952825283379560127884106522112317672175978929076334926637956110659666197615130212275768160069349111289745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2457820140084342118796160977234643613547349575069520805900464547623315265423908679362967130308795249601182270564697629095075929962253080815885990711432413446144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (135180107704638816533788853747905398745104226628823644324525550119282339598314977364963192166983738728065024881058369600229176147923919444873729489128782739537920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-21235426729097563829533752641488480517573827389136454957837536739992308181858734109629966799083297773698127562086594355401933771884260456 : Int) * 2457820140084342118796160977234643613547349575069520805900464547623315265423908679362967130308795249601182270564697629095075929962253080815885990711432413446144 + (46938367714072226011411721523983483463877624958778729271624104212623052003929754558053362055990799443475808477159093801791200693732794563267535999993 : Int) * 74382354272959307230331905281493952825283379560127884106522112317672175978929076334926637956110659666197615130212275768160069349111289745) * (135180107704638816533788853747905398745104226628823644324525550119282339598314977364963192166983738728065024881058369600229176147923919444873729489128782739537920 : Int) = (-38592584225919273139234023474013136802674801317008145763176249969329826212068080284087597609130305273675851744055878490808890054391333468516020476210474470225281 : Int) * 74382354272959307230331905281493952825283379560127884106522112317672175978929076334926637956110659666197615130212275768160069349111289745 * 2457820140084342118796160977234643613547349575069520805900464547623315265423908679362967130308795249601182270564697629095075929962253080815885990711432413446144 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082F02LogY) * q11EdgeS001G001082F02LogP6) / ((1 : Rat) - (q11EdgeS001G001082F02LogY ^ 2))))) = N3.frac (-38592584225919273139234023474013136802674801317008145763176249969329826212068080284087597609130305273675851744055878490808890054391333468516020476210474470225281) (135180107704638816533788853747905398745104226628823644324525550119282339598314977364963192166983738728065024881058369600229176147923919444873729489128782739537920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (135180107704638816533788853747905398745104226628823644324525550119282339598314977364963192166983738728065024881058369600229176147923919444873729489128782739537920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826443266983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (135180107704638816533788853747905398745104226628823644324525550119282339598314977364963192166983738728065024881058369600229176147923919444873729489128782739537920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-38592584225919273139234023474013136802674801317008145763176249969329826212068080284087597609130305273675851744055878490808890054391333468516020476210474470225281 : Int) * 826443266983 + (1 : Int) * 135180107704638816533788853747905398745104226628823644324525550119282339598314977364963192166983738728065024881058369600229176147923919444873729489128782739537920) * (135180107704638816533788853747905398745104226628823644324525550119282339598314977364963192166983738728065024881058369600229176147923919444873729489128782739537920 : Int) = (-38592584225755704612385078280186273764001195581888089997598980655888448597882997015644125139133762577954519229944746313576272323338799311230887678197467018311041 : Int) * 135180107704638816533788853747905398745104226628823644324525550119282339598314977364963192166983738728065024881058369600229176147923919444873729489128782739537920 * 826443266983 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082F02LogY) * q11EdgeS001G001082F02LogP6) / ((1 : Rat) - (q11EdgeS001G001082F02LogY ^ 2))))) + ((q11EdgeS001G001082F02LogUp - q11EdgeS001G001082F02LogDown) / q11EdgeS001G001082F02LogDown)) = N3.frac (-38592584225755704612385078280186273764001195581888089997598980655888448597882997015644125139133762577954519229944746313576272323338799311230887678197467018311041) (135180107704638816533788853747905398745104226628823644324525550119282339598314977364963192166983738728065024881058369600229176147923919444873729489128782739537920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G001082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (135180107704638816533788853747905398745104226628823644324525550119282339598314977364963192166983738728065024881058369600229176147923919444873729489128782739537920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2578355936138893442798401904066188788320621998383019339075575830827376167265224025058044284190821432648945329304854766850074313124159230134462919027877478400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-38592584225755704612385078280186273764001195581888089997598980655888448597882997015644125139133762577954519229944746313576272323338799311230887678197467018311041 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 135180107704638816533788853747905398745104226628823644324525550119282339598314977364963192166983738728065024881058369600229176147923919444873729489128782739537920) * (2578355936138893442798401904066188788320621998383019339075575830827376167265224025058044284190821432648945329304854766850074313124159230134462919027877478400000000000000000000 : Int) = (8199805610476397982815613833685067868985627350539441382759508545932995449484441410411899209839257816290555812149747386792127966795720935571260254642113710576154982510171729731 : Int) * 135180107704638816533788853747905398745104226628823644324525550119282339598314977364963192166983738728065024881058369600229176147923919444873729489128782739537920 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082F02LogY) * q11EdgeS001G001082F02LogP6) / ((1 : Rat) - (q11EdgeS001G001082F02LogY ^ 2))))) + ((q11EdgeS001G001082F02LogUp - q11EdgeS001G001082F02LogDown) / q11EdgeS001G001082F02LogDown)) + ((q11EdgeS001G001082F02LogK : Rat) * L2.hi)) = N3.frac (8199805610476397982815613833685067868985627350539441382759508545932995449484441410411899209839257816290555812149747386792127966795720935571260254642113710576154982510171729731) (2578355936138893442798401904066188788320621998383019339075575830827376167265224025058044284190821432648945329304854766850074313124159230134462919027877478400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2578355936138893442798401904066188788320621998383019339075575830827376167265224025058044284190821432648945329304854766850074313124159230134462919027877478400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3496717225012 : Int) * 2578355936138893442798401904066188788320621998383019339075575830827376167265224025058044284190821432648945329304854766850074313124159230134462919027877478400000000000000000000 ≤ (8199805610374797546107682494543120189676149865170977456353249950152352991537735654425262911290101867485602496153035850320561896741574014764434882314079195021005166999504998589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1161918260917530819465618101441378618991017153684029043125341321480376814835679685803570622917880533942942470373202055798039974621788795735220460941175938532458784839973208064 rfl
  have hInt115 : (8199805610374797546107682494543120189676149865170977456353249950152352991537735654425262911290101867485602496153035850320561896741574014764434882314079195021005166999504998589 : Int) * 1099511627776 < ((3496717225012 : Int)+1) * 2578355936138893442798401904066188788320621998383019339075575830827376167265224025058044284190821432648945329304854766850074313124159230134462919027877478400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1416437675221362623332783802624810169329604844698990295950234509346999352429544339254473661272940898706002858931652711052034338502370434399242458086701539867541215160026791935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082F02LogY) * q11EdgeS001G001082F02LogP6) / ((1 : Rat) - (q11EdgeS001G001082F02LogY ^ 2))))) + ((q11EdgeS001G001082F02LogK : Rat) * L2.lo))) = N3.frac (3496717225012) 1099511627776 := root129_rdn_cert (3496717225012 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2578355936138893442798401904066188788320621998383019339075575830827376167265224025058044284190821432648945329304854766850074313124159230134462919027877478400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3496717225056 : Int)-1) * 2578355936138893442798401904066188788320621998383019339075575830827376167265224025058044284190821432648945329304854766850074313124159230134462919027877478400000000000000000000 < (8199805610476397982815613833685067868985627350539441382759508545932995449484441410411899209839257816290555812149747386792127966795720935571260254642113710576154982510171729731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2003474554435162168740732227184486322707266082895855983641774963943274044206180128977630824120501333271494639234048306411173865653670279327811779496810319011729033829344608255 rfl
  have hInt119 : (8199805610476397982815613833685067868985627350539441382759508545932995449484441410411899209839257816290555812149747386792127966795720935571260254642113710576154982510171729731 : Int) * 1099511627776 ≤ (3496717225056 : Int) * 2578355936138893442798401904066188788320621998383019339075575830827376167265224025058044284190821432648945329304854766850074313124159230134462919027877478400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 574881381703731274057669676881702465613355915487163355433800866884102123059043896080413460070320099377450690070806460438900447470488950806651139531067159388270966170655391744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082F02LogY) * q11EdgeS001G001082F02LogP6) / ((1 : Rat) - (q11EdgeS001G001082F02LogY ^ 2))))) + ((q11EdgeS001G001082F02LogUp - q11EdgeS001G001082F02LogDown) / q11EdgeS001G001082F02LogDown)) + ((q11EdgeS001G001082F02LogK : Rat) * L2.hi))) = N3.frac (3496717225056) 1099511627776 := root129_rup_cert (3496717225056 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G001082F02LogPositive.lo = N3.frac (874179306253) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G001082F02LogPositive.hi = N3.frac (109272413283) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3496717225012 : Int) * 274877906944 = (874179306253 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082F02LogY) * q11EdgeS001G001082F02LogP6) / ((1 : Rat) - (q11EdgeS001G001082F02LogY ^ 2))))) + ((q11EdgeS001G001082F02LogK : Rat) * L2.lo))) = q11EdgeS001G001082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3496717225056 : Int) * 34359738368 = (109272413283 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G001082F02LogY * q11EdgeS001G001082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082F02LogY) * q11EdgeS001G001082F02LogP6) / ((1 : Rat) - (q11EdgeS001G001082F02LogY ^ 2))))) + ((q11EdgeS001G001082F02LogUp - q11EdgeS001G001082F02LogDown) / q11EdgeS001G001082F02LogDown)) + ((q11EdgeS001G001082F02LogK : Rat) * L2.hi))) = q11EdgeS001G001082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G001082F02LogValue : QI := ⟨((874179306253 : Rat) / 274877906944), ((109272413283 : Rat) / 34359738368)⟩
theorem q11EdgeS001G001082F02LogValue_exact : logI q11EdgeS001G001082F02LogArgument = q11EdgeS001G001082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G001082F02LogArgument q11EdgeS001G001082F02LogK q11EdgeS001G001082F02LogPositive q11EdgeS001G001082F02LogValue q11EdgeS001G001082F02LogK_exact q11EdgeS001G001082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F02LogArgument = N3.frac (964058422276730489306116907847076006787081) (40081148318636128665559733340702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40081148318636128665559733340702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40081148318636128665559733340702024999999 rfl
  have hInt7 : (0 : Int) * 40081148318636128665559733340702025000000 < (964058422276730489306116907847076006787081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 964058422276730489306116907847076006787080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G001082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082F02LogPositive.lo = N3.frac (874179306253) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G001082F02LogPositive.hi = N3.frac (109272413283) (34359738368) := rfl
  have hBridge11 : q11EdgeS001G001082F02LogValue.lo = N3.frac (874179306253) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G001082F02LogValue.hi = N3.frac (109272413283) (34359738368) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (874179306253 : Int) * 274877906944 = (874179306253 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G001082F02LogPositive.lo = q11EdgeS001G001082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (109272413283 : Int) * 34359738368 = (109272413283 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS001G001082F02LogPositive.hi = q11EdgeS001G001082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G001082F02AtanMagnitude : Rat := ((981756464268549696509 : Rat) / 14583111590000000000)
def q11EdgeS001G001082F02AtanReduced : Rat := ((14583111590000000000 : Rat) / 981756464268549696509)
def q11EdgeS001G001082F02AtanRatio : Rat := ((14583111590000000000 : Rat) / 981756464268549696509)
def q11EdgeS001G001082F02AtanDown : Rat := ((16332258911 : Rat) / 1099511627776)
def q11EdgeS001G001082F02AtanUp : Rat := ((510383091 : Rat) / 34359738368)
def q11EdgeS001G001082F02AtanIndex : Nat := 0
theorem q11EdgeS001G001082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G001082F02AtanArgument = q11EdgeS001G001082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G001082F02AtanArgument = N3.frac (981756464268549696509) (14583111590000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt5 : (0 : Int) * 14583111590000000000 ≤ (981756464268549696509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 981756464268549696509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G001082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G001082F02AtanMagnitude = N3.frac (981756464268549696509) (14583111590000000000) := rfl
  have hInt8 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (981756464268549696509 : Int) * 14583111590000000000 = (981756464268549696509 : Int) * 14583111590000000000 := rfl
  have hBridge11 : q11EdgeS001G001082F02AtanArgument = q11EdgeS001G001082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G001082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G001082F02AtanMagnitude = q11EdgeS001G001082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G001082F02AtanMagnitude = N3.frac (981756464268549696509) (14583111590000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt5 : (1 : Int) * 14583111590000000000 < (981756464268549696509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 967173352678549696508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G001082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (981756464268549696509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (981756464268549696509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14583111590000000000 * (981756464268549696509 : Int) = (14583111590000000000 : Int) * 1 * (981756464268549696509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G001082F02AtanMagnitude) = N3.frac (14583111590000000000) (981756464268549696509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G001082F02AtanReduced = N3.frac (14583111590000000000) (981756464268549696509) := rfl
  have hInt14 : (981756464268549696509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (981756464268549696509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14583111590000000000 : Int) * 981756464268549696509 = (14583111590000000000 : Int) * 981756464268549696509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G001082F02AtanMagnitude) = q11EdgeS001G001082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G001082F02AtanIndex_exact : atIdx q11EdgeS001G001082F02AtanReduced = q11EdgeS001G001082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G001082F02AtanReduced = N3.frac (14583111590000000000) (981756464268549696509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (981756464268549696509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 981756464268549696508 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14583111590000000000 : Int) * 8 < (1 : Int) * 981756464268549696509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 865091571548549696508 rfl
  have hBridge13 : q11EdgeS001G001082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G001082F02AtanIndex]
theorem q11EdgeS001G001082F02AtanRatio_exact : (q11EdgeS001G001082F02AtanReduced - (q11EdgeS001G001082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G001082F02AtanReduced * ((q11EdgeS001G001082F02AtanIndex : Rat) / 4)) = q11EdgeS001G001082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G001082F02AtanReduced = N3.frac (14583111590000000000) (981756464268549696509) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G001082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G001082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G001082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G001082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (981756464268549696509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (981756464268549696509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14583111590000000000 : Int) * 1 - (0 : Int) * 981756464268549696509) * (981756464268549696509 : Int) = (14583111590000000000 : Int) * 981756464268549696509 * 1 := rfl
  have hBridge16 : (q11EdgeS001G001082F02AtanReduced - ((q11EdgeS001G001082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (14583111590000000000) (981756464268549696509) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (981756464268549696509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14583111590000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 981756464268549696509 * 1 := rfl
  have hBridge22 : (q11EdgeS001G001082F02AtanReduced * ((q11EdgeS001G001082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G001082F02AtanReduced * ((q11EdgeS001G001082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (981756464268549696509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (981756464268549696509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14583111590000000000 : Int) * 1 * (981756464268549696509 : Int) = (14583111590000000000 : Int) * 981756464268549696509 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082F02AtanReduced - ((q11EdgeS001G001082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082F02AtanReduced * ((q11EdgeS001G001082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14583111590000000000) (981756464268549696509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G001082F02AtanRatio = N3.frac (14583111590000000000) (981756464268549696509) := rfl
  have hInt35 : (981756464268549696509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (981756464268549696509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14583111590000000000 : Int) * 981756464268549696509 = (14583111590000000000 : Int) * 981756464268549696509 := rfl
  have hBridge38 : ((q11EdgeS001G001082F02AtanReduced - ((q11EdgeS001G001082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082F02AtanReduced * ((q11EdgeS001G001082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G001082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G001082F02AtanDown_exact : rdn q11EdgeS001G001082F02AtanRatio = q11EdgeS001G001082F02AtanDown := by
  have hBridge1 : q11EdgeS001G001082F02AtanRatio = N3.frac (14583111590000000000) (981756464268549696509) := rfl
  have hInt2 : 0 < (981756464268549696509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (16332258911 : Int) * 981756464268549696509 ≤ (14583111590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 378077645984539158301 rfl
  have hInt4 : (14583111590000000000 : Int) * 1099511627776 < ((16332258911 : Int)+1) * 981756464268549696509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 603678818284010538207 rfl
  have hBridge5 : (rdn q11EdgeS001G001082F02AtanRatio) = N3.frac (16332258911) 1099511627776 := root129_rdn_cert (16332258911 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082F02AtanDown = N3.frac (16332258911) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16332258911 : Int) * 1099511627776 = (16332258911 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G001082F02AtanRatio) = q11EdgeS001G001082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G001082F02AtanUp_exact : rup q11EdgeS001G001082F02AtanRatio = q11EdgeS001G001082F02AtanUp := by
  have hBridge1 : q11EdgeS001G001082F02AtanRatio = N3.frac (14583111590000000000) (981756464268549696509) := rfl
  have hInt2 : 0 < (981756464268549696509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((16332258912 : Int)-1) * 981756464268549696509 < (14583111590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 378077645984539158300 rfl
  have hInt4 : (14583111590000000000 : Int) * 1099511627776 ≤ (16332258912 : Int) * 981756464268549696509 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 603678818284010538208 rfl
  have hBridge5 : (rup q11EdgeS001G001082F02AtanRatio) = N3.frac (16332258912) 1099511627776 := root129_rup_cert (16332258912 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082F02AtanUp = N3.frac (510383091) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16332258912 : Int) * 34359738368 = (510383091 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G001082F02AtanRatio) = q11EdgeS001G001082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G001082F02AtanH0 : Rat := ((8946837843137577869763329195022710529693232398501848361359489952566810972348905783916180992261483265693899759655154098643973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G001082F02AtanH1 : Rat := ((2466738471542421309831625414036638327440873254813026853653783020306936535385964712983470799156564027 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G001082F02AtanH2 : Rat := ((1224232075793729334406226035505652789825580138962856531161276238444550818693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G001082F02AtanH3 : Rat := ((144663836225503617012070197735244712644471831380415 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G001082F02AtanH4 : Rat := ((13295783331630697471614647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G001082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082F02AtanP1 : Rat := ((266742681135938905921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G001082F02AtanP2 : Rat := ((71151657939589177453628014544998488858241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G001082F02AtanP3 : Rat := ((18979184006073231767338475671698405068358402482108590004544961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G001082F02AtanP4 : Rat := ((5062558427552303633013170180978761996256465315828022279867337584514239415793614081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G001082F02AtanP5 : Rat := ((1350400408372644392598571420258534029928395992635636190615891024543770240706690941073729267109639873601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G001082F02AtanP6 : Rat := ((360209425536385966410808384205184469290358796097099074834838970038758508887161960958485947770835098395073478650636670491521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G001082F02AtanH6_exact : hsum (-q11EdgeS001G001082F02AtanDown ^ 2) 6 0 = q11EdgeS001G001082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G001082F02AtanDown = N3.frac (16332258911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16332258911 : Int) * (16332258911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (266742681135938905921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F02AtanDown ^ 2) = (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) := pow_two q11EdgeS001G001082F02AtanDown
  have hBridge8 : (q11EdgeS001G001082F02AtanDown ^ 2) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F02AtanDown ^ 2)) = N3.frac (-266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G001082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G001082F02AtanH5_exact : hsum (-q11EdgeS001G001082F02AtanDown ^ 2) 5 1 = q11EdgeS001G001082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G001082F02AtanDown = N3.frac (16332258911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16332258911 : Int) * (16332258911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (266742681135938905921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F02AtanDown ^ 2) = (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) := pow_two q11EdgeS001G001082F02AtanDown
  have hBridge8 : (q11EdgeS001G001082F02AtanDown ^ 2) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F02AtanDown ^ 2)) = N3.frac (-266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-266742681135938905921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F02AtanDown ^ 2)) * q11EdgeS001G001082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082F02AtanDown ^ 2)) * q11EdgeS001G001082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082F02AtanDown ^ 2)) * q11EdgeS001G001082F02AtanH6)) = q11EdgeS001G001082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F02AtanDown ^ 2) 5 0 q11EdgeS001G001082F02AtanH6 q11EdgeS001G001082F02AtanH5 q11EdgeS001G001082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9233add246eb47ce : q11EdgeS001G001082F02AtanH4 = N3.frac (13295783331630697471614647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G001082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F02AtanH4_exact : hsum (-q11EdgeS001G001082F02AtanDown ^ 2) 4 2 = q11EdgeS001G001082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G001082F02AtanDown = N3.frac (16332258911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16332258911 : Int) * (16332258911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (266742681135938905921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F02AtanDown ^ 2) = (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) := pow_two q11EdgeS001G001082F02AtanDown
  have hBridge8 : (q11EdgeS001G001082F02AtanDown ^ 2) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F02AtanDown ^ 2)) = N3.frac (-266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F02AtanH4 = N3.frac (13295783331630697471614647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9233add246eb47ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-266742681135938905921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-266742681135938905921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F02AtanDown ^ 2)) * q11EdgeS001G001082F02AtanH5) = N3.frac (-266742681135938905921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-266742681135938905921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295783331630697471614647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082F02AtanDown ^ 2)) * q11EdgeS001G001082F02AtanH5)) = N3.frac (13295783331630697471614647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295783331630697471614647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295783331630697471614647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082F02AtanDown ^ 2)) * q11EdgeS001G001082F02AtanH5)) = q11EdgeS001G001082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F02AtanDown ^ 2) 4 1 q11EdgeS001G001082F02AtanH5 q11EdgeS001G001082F02AtanH4 q11EdgeS001G001082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_406b96f8e0a2c3b8 : q11EdgeS001G001082F02AtanH3 = N3.frac (144663836225503617012070197735244712644471831380415) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G001082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F02AtanH3_exact : hsum (-q11EdgeS001G001082F02AtanDown ^ 2) 3 3 = q11EdgeS001G001082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G001082F02AtanDown = N3.frac (16332258911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16332258911 : Int) * (16332258911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (266742681135938905921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F02AtanDown ^ 2) = (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) := pow_two q11EdgeS001G001082F02AtanDown
  have hBridge8 : (q11EdgeS001G001082F02AtanDown ^ 2) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F02AtanDown ^ 2)) = N3.frac (-266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F02AtanH3 = N3.frac (144663836225503617012070197735244712644471831380415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_406b96f8e0a2c3b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F02AtanH4 = N3.frac (13295783331630697471614647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9233add246eb47ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-266742681135938905921 : Int) * (13295783331630697471614647 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-3546552893681698584942957666758043066498624887 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F02AtanDown ^ 2)) * q11EdgeS001G001082F02AtanH4) = N3.frac (-3546552893681698584942957666758043066498624887) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-3546552893681698584942957666758043066498624887 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144663836225503617012070197735244712644471831380415 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082F02AtanDown ^ 2)) * q11EdgeS001G001082F02AtanH4)) = N3.frac (144663836225503617012070197735244712644471831380415) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144663836225503617012070197735244712644471831380415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144663836225503617012070197735244712644471831380415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082F02AtanDown ^ 2)) * q11EdgeS001G001082F02AtanH4)) = q11EdgeS001G001082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F02AtanDown ^ 2) 3 2 q11EdgeS001G001082F02AtanH4 q11EdgeS001G001082F02AtanH3 q11EdgeS001G001082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3116e0aee9cb8fad : q11EdgeS001G001082F02AtanH2 = N3.frac (1224232075793729334406226035505652789825580138962856531161276238444550818693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G001082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F02AtanH2_exact : hsum (-q11EdgeS001G001082F02AtanDown ^ 2) 2 4 = q11EdgeS001G001082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G001082F02AtanDown = N3.frac (16332258911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16332258911 : Int) * (16332258911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (266742681135938905921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F02AtanDown ^ 2) = (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) := pow_two q11EdgeS001G001082F02AtanDown
  have hBridge8 : (q11EdgeS001G001082F02AtanDown ^ 2) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F02AtanDown ^ 2)) = N3.frac (-266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F02AtanH2 = N3.frac (1224232075793729334406226035505652789825580138962856531161276238444550818693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3116e0aee9cb8fad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F02AtanH3 = N3.frac (144663836225503617012070197735244712644471831380415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_406b96f8e0a2c3b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-266742681135938905921 : Int) * (144663836225503617012070197735244712644471831380415 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-38588019538201198999826501837948328573240314389481363399371810246937215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F02AtanDown ^ 2)) * q11EdgeS001G001082F02AtanH3) = N3.frac (-38588019538201198999826501837948328573240314389481363399371810246937215) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-38588019538201198999826501837948328573240314389481363399371810246937215 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224232075793729334406226035505652789825580138962856531161276238444550818693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082F02AtanDown ^ 2)) * q11EdgeS001G001082F02AtanH3)) = N3.frac (1224232075793729334406226035505652789825580138962856531161276238444550818693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224232075793729334406226035505652789825580138962856531161276238444550818693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224232075793729334406226035505652789825580138962856531161276238444550818693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082F02AtanDown ^ 2)) * q11EdgeS001G001082F02AtanH3)) = q11EdgeS001G001082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F02AtanDown ^ 2) 2 3 q11EdgeS001G001082F02AtanH3 q11EdgeS001G001082F02AtanH2 q11EdgeS001G001082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_96a420163205a87c : q11EdgeS001G001082F02AtanH1 = N3.frac (2466738471542421309831625414036638327440873254813026853653783020306936535385964712983470799156564027) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G001082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F02AtanH1_exact : hsum (-q11EdgeS001G001082F02AtanDown ^ 2) 1 5 = q11EdgeS001G001082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G001082F02AtanDown = N3.frac (16332258911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16332258911 : Int) * (16332258911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (266742681135938905921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F02AtanDown ^ 2) = (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) := pow_two q11EdgeS001G001082F02AtanDown
  have hBridge8 : (q11EdgeS001G001082F02AtanDown ^ 2) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F02AtanDown ^ 2)) = N3.frac (-266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F02AtanH1 = N3.frac (2466738471542421309831625414036638327440873254813026853653783020306936535385964712983470799156564027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_96a420163205a87c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F02AtanH2 = N3.frac (1224232075793729334406226035505652789825580138962856531161276238444550818693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3116e0aee9cb8fad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-266742681135938905921 : Int) * (1224232075793729334406226035505652789825580138962856531161276238444550818693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-326554946229835334624656589194364925250468508907095635050036727727247890675122293050411255181253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F02AtanDown ^ 2)) * q11EdgeS001G001082F02AtanH2) = N3.frac (-326554946229835334624656589194364925250468508907095635050036727727247890675122293050411255181253) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-326554946229835334624656589194364925250468508907095635050036727727247890675122293050411255181253 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466738471542421309831625414036638327440873254813026853653783020306936535385964712983470799156564027 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082F02AtanDown ^ 2)) * q11EdgeS001G001082F02AtanH2)) = N3.frac (2466738471542421309831625414036638327440873254813026853653783020306936535385964712983470799156564027) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466738471542421309831625414036638327440873254813026853653783020306936535385964712983470799156564027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466738471542421309831625414036638327440873254813026853653783020306936535385964712983470799156564027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082F02AtanDown ^ 2)) * q11EdgeS001G001082F02AtanH2)) = q11EdgeS001G001082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F02AtanDown ^ 2) 1 4 q11EdgeS001G001082F02AtanH2 q11EdgeS001G001082F02AtanH1 q11EdgeS001G001082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_01dea48f3782f0c6 : q11EdgeS001G001082F02AtanH0 = N3.frac (8946837843137577869763329195022710529693232398501848361359489952566810972348905783916180992261483265693899759655154098643973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G001082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F02AtanH0_exact : hsum (-q11EdgeS001G001082F02AtanDown ^ 2) 0 6 = q11EdgeS001G001082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G001082F02AtanDown = N3.frac (16332258911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16332258911 : Int) * (16332258911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (266742681135938905921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F02AtanDown ^ 2) = (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) := pow_two q11EdgeS001G001082F02AtanDown
  have hBridge8 : (q11EdgeS001G001082F02AtanDown ^ 2) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F02AtanDown ^ 2)) = N3.frac (-266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F02AtanH0 = N3.frac (8946837843137577869763329195022710529693232398501848361359489952566810972348905783916180992261483265693899759655154098643973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01dea48f3782f0c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F02AtanH1 = N3.frac (2466738471542421309831625414036638327440873254813026853653783020306936535385964712983470799156564027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_96a420163205a87c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-266742681135938905921 : Int) * (2466738471542421309831625414036638327440873254813026853653783020306936535385964712983470799156564027 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-657984433560393394430735967725614859198173651411110598744717846533037939448955475540156854194320231504731230415965903867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F02AtanDown ^ 2)) * q11EdgeS001G001082F02AtanH1) = N3.frac (-657984433560393394430735967725614859198173651411110598744717846533037939448955475540156854194320231504731230415965903867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-657984433560393394430735967725614859198173651411110598744717846533037939448955475540156854194320231504731230415965903867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946837843137577869763329195022710529693232398501848361359489952566810972348905783916180992261483265693899759655154098643973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082F02AtanDown ^ 2)) * q11EdgeS001G001082F02AtanH1)) = N3.frac (8946837843137577869763329195022710529693232398501848361359489952566810972348905783916180992261483265693899759655154098643973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946837843137577869763329195022710529693232398501848361359489952566810972348905783916180992261483265693899759655154098643973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946837843137577869763329195022710529693232398501848361359489952566810972348905783916180992261483265693899759655154098643973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082F02AtanDown ^ 2)) * q11EdgeS001G001082F02AtanH1)) = q11EdgeS001G001082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F02AtanDown ^ 2) 0 5 q11EdgeS001G001082F02AtanH1 q11EdgeS001G001082F02AtanH0 q11EdgeS001G001082F02AtanH1_exact hBridge33
theorem q11EdgeS001G001082F02AtanP0_exact : (q11EdgeS001G001082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G001082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G001082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_83e9611a33917314 : q11EdgeS001G001082F02AtanP1 = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G001082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F02AtanP1_exact : (q11EdgeS001G001082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G001082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G001082F02AtanP1 = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_83e9611a33917314
  have hBridge2 : q11EdgeS001G001082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082F02AtanDown = N3.frac (16332258911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16332258911 : Int) * (16332258911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (266742681135938905921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F02AtanDown ^ 2) = (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) := pow_two q11EdgeS001G001082F02AtanDown
  have hBridge10 : (q11EdgeS001G001082F02AtanDown ^ 2) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (266742681135938905921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (266742681135938905921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F02AtanP0 * (q11EdgeS001G001082F02AtanDown ^ 2)) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (266742681135938905921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (266742681135938905921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F02AtanP0 * (q11EdgeS001G001082F02AtanDown ^ 2)) = q11EdgeS001G001082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F02AtanDown ^ 2) 0 q11EdgeS001G001082F02AtanP0 q11EdgeS001G001082F02AtanP1 q11EdgeS001G001082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b9687aa8d2377a5f : q11EdgeS001G001082F02AtanP2 = N3.frac (71151657939589177453628014544998488858241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G001082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F02AtanP2_exact : (q11EdgeS001G001082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G001082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G001082F02AtanP2 = N3.frac (71151657939589177453628014544998488858241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b9687aa8d2377a5f
  have hBridge2 : q11EdgeS001G001082F02AtanP1 = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_83e9611a33917314
  have hBridge3 : q11EdgeS001G001082F02AtanDown = N3.frac (16332258911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16332258911 : Int) * (16332258911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (266742681135938905921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F02AtanDown ^ 2) = (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) := pow_two q11EdgeS001G001082F02AtanDown
  have hBridge10 : (q11EdgeS001G001082F02AtanDown ^ 2) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (266742681135938905921 : Int) * (266742681135938905921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (71151657939589177453628014544998488858241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F02AtanP1 * (q11EdgeS001G001082F02AtanDown ^ 2)) = N3.frac (71151657939589177453628014544998488858241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71151657939589177453628014544998488858241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (71151657939589177453628014544998488858241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F02AtanP1 * (q11EdgeS001G001082F02AtanDown ^ 2)) = q11EdgeS001G001082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F02AtanDown ^ 2) 1 q11EdgeS001G001082F02AtanP1 q11EdgeS001G001082F02AtanP2 q11EdgeS001G001082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fd7fdac55f75835d : q11EdgeS001G001082F02AtanP3 = N3.frac (18979184006073231767338475671698405068358402482108590004544961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G001082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F02AtanP3_exact : (q11EdgeS001G001082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G001082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G001082F02AtanP3 = N3.frac (18979184006073231767338475671698405068358402482108590004544961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fd7fdac55f75835d
  have hBridge2 : q11EdgeS001G001082F02AtanP2 = N3.frac (71151657939589177453628014544998488858241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b9687aa8d2377a5f
  have hBridge3 : q11EdgeS001G001082F02AtanDown = N3.frac (16332258911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16332258911 : Int) * (16332258911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (266742681135938905921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F02AtanDown ^ 2) = (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) := pow_two q11EdgeS001G001082F02AtanDown
  have hBridge10 : (q11EdgeS001G001082F02AtanDown ^ 2) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71151657939589177453628014544998488858241 : Int) * (266742681135938905921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (18979184006073231767338475671698405068358402482108590004544961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F02AtanP2 * (q11EdgeS001G001082F02AtanDown ^ 2)) = N3.frac (18979184006073231767338475671698405068358402482108590004544961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18979184006073231767338475671698405068358402482108590004544961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (18979184006073231767338475671698405068358402482108590004544961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F02AtanP2 * (q11EdgeS001G001082F02AtanDown ^ 2)) = q11EdgeS001G001082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F02AtanDown ^ 2) 2 q11EdgeS001G001082F02AtanP2 q11EdgeS001G001082F02AtanP3 q11EdgeS001G001082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0ddd74de953af6b6 : q11EdgeS001G001082F02AtanP4 = N3.frac (5062558427552303633013170180978761996256465315828022279867337584514239415793614081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G001082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F02AtanP4_exact : (q11EdgeS001G001082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G001082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G001082F02AtanP4 = N3.frac (5062558427552303633013170180978761996256465315828022279867337584514239415793614081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ddd74de953af6b6
  have hBridge2 : q11EdgeS001G001082F02AtanP3 = N3.frac (18979184006073231767338475671698405068358402482108590004544961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fd7fdac55f75835d
  have hBridge3 : q11EdgeS001G001082F02AtanDown = N3.frac (16332258911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16332258911 : Int) * (16332258911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (266742681135938905921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F02AtanDown ^ 2) = (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) := pow_two q11EdgeS001G001082F02AtanDown
  have hBridge10 : (q11EdgeS001G001082F02AtanDown ^ 2) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18979184006073231767338475671698405068358402482108590004544961 : Int) * (266742681135938905921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5062558427552303633013170180978761996256465315828022279867337584514239415793614081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F02AtanP3 * (q11EdgeS001G001082F02AtanDown ^ 2)) = N3.frac (5062558427552303633013170180978761996256465315828022279867337584514239415793614081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5062558427552303633013170180978761996256465315828022279867337584514239415793614081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5062558427552303633013170180978761996256465315828022279867337584514239415793614081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F02AtanP3 * (q11EdgeS001G001082F02AtanDown ^ 2)) = q11EdgeS001G001082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F02AtanDown ^ 2) 3 q11EdgeS001G001082F02AtanP3 q11EdgeS001G001082F02AtanP4 q11EdgeS001G001082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_97b1d944ccc11e2d : q11EdgeS001G001082F02AtanP5 = N3.frac (1350400408372644392598571420258534029928395992635636190615891024543770240706690941073729267109639873601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G001082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F02AtanP5_exact : (q11EdgeS001G001082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G001082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G001082F02AtanP5 = N3.frac (1350400408372644392598571420258534029928395992635636190615891024543770240706690941073729267109639873601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_97b1d944ccc11e2d
  have hBridge2 : q11EdgeS001G001082F02AtanP4 = N3.frac (5062558427552303633013170180978761996256465315828022279867337584514239415793614081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ddd74de953af6b6
  have hBridge3 : q11EdgeS001G001082F02AtanDown = N3.frac (16332258911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16332258911 : Int) * (16332258911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (266742681135938905921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F02AtanDown ^ 2) = (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) := pow_two q11EdgeS001G001082F02AtanDown
  have hBridge10 : (q11EdgeS001G001082F02AtanDown ^ 2) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5062558427552303633013170180978761996256465315828022279867337584514239415793614081 : Int) * (266742681135938905921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1350400408372644392598571420258534029928395992635636190615891024543770240706690941073729267109639873601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F02AtanP4 * (q11EdgeS001G001082F02AtanDown ^ 2)) = N3.frac (1350400408372644392598571420258534029928395992635636190615891024543770240706690941073729267109639873601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1350400408372644392598571420258534029928395992635636190615891024543770240706690941073729267109639873601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1350400408372644392598571420258534029928395992635636190615891024543770240706690941073729267109639873601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F02AtanP4 * (q11EdgeS001G001082F02AtanDown ^ 2)) = q11EdgeS001G001082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F02AtanDown ^ 2) 4 q11EdgeS001G001082F02AtanP4 q11EdgeS001G001082F02AtanP5 q11EdgeS001G001082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a5921d150b891059 : q11EdgeS001G001082F02AtanP6 = N3.frac (360209425536385966410808384205184469290358796097099074834838970038758508887161960958485947770835098395073478650636670491521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G001082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F02AtanP6_exact : (q11EdgeS001G001082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G001082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G001082F02AtanP6 = N3.frac (360209425536385966410808384205184469290358796097099074834838970038758508887161960958485947770835098395073478650636670491521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a5921d150b891059
  have hBridge2 : q11EdgeS001G001082F02AtanP5 = N3.frac (1350400408372644392598571420258534029928395992635636190615891024543770240706690941073729267109639873601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_97b1d944ccc11e2d
  have hBridge3 : q11EdgeS001G001082F02AtanDown = N3.frac (16332258911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16332258911 : Int) * (16332258911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (266742681135938905921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F02AtanDown ^ 2) = (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanDown) := pow_two q11EdgeS001G001082F02AtanDown
  have hBridge10 : (q11EdgeS001G001082F02AtanDown ^ 2) = N3.frac (266742681135938905921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1350400408372644392598571420258534029928395992635636190615891024543770240706690941073729267109639873601 : Int) * (266742681135938905921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (360209425536385966410808384205184469290358796097099074834838970038758508887161960958485947770835098395073478650636670491521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F02AtanP5 * (q11EdgeS001G001082F02AtanDown ^ 2)) = N3.frac (360209425536385966410808384205184469290358796097099074834838970038758508887161960958485947770835098395073478650636670491521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (360209425536385966410808384205184469290358796097099074834838970038758508887161960958485947770835098395073478650636670491521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (360209425536385966410808384205184469290358796097099074834838970038758508887161960958485947770835098395073478650636670491521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F02AtanP5 * (q11EdgeS001G001082F02AtanDown ^ 2)) = q11EdgeS001G001082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F02AtanDown ^ 2) 5 q11EdgeS001G001082F02AtanP5 q11EdgeS001G001082F02AtanP6 q11EdgeS001G001082F02AtanP5_exact hBridge19
def q11EdgeS001G001082F02AtanSeries : QI := ⟨((2296459694929501898417799315314590615006871952354761027876422128453981492221881508958868865664435751769981736852578581376800897840031303730595936893078584308649 : Rat) / (45045 * 2 ^ 520)), ((2296459695070121061866823954800022959039341841121609796258173450183709249931422891535533350462162935688235158444388316608867863457654685784160465210893627149399 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G001082F02AtanShifted : QI := ⟨((2296459694929501898417799315314590615006871952354761027876422128453981492221881508958868865664435751769981736852578581376800897840031303730595936893078584308649 : Rat) / (45045 * 2 ^ 520)), ((2296459695070121061866823954800022959039341841121609796258173450183709249931422891535533350462162935688235158444388316608867863457654685784160465210893627149399 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G001082F02AtanPositive : QI := ⟨((4588473103095089325457888251581685210508213569295754021213135127249659591688773237406190539392307431393369698267571635182078118035152163142239226967841869536449230803118655557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4588473103097771423164150585756545032410695968139584171093763819961816187646051973499219494213666984274379852402814055117389392496596951506254232617245119913953455442266093499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G001082F02AtanValue : QI := ⟨((855388884157 : Rat) / 549755813888), ((427694442079 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_144534e945b3e53a : q11EdgeS001G001082F02AtanSeries.lo = N3.frac (2296459694929501898417799315314590615006871952354761027876422128453981492221881508958868865664435751769981736852578581376800897840031303730595936893078584308649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d814c9076abad90 : q11EdgeS001G001082F02AtanSeries.hi = N3.frac (2296459695070121061866823954800022959039341841121609796258173450183709249931422891535533350462162935688235158444388316608867863457654685784160465210893627149399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F02AtanSeries_exact : atser q11EdgeS001G001082F02AtanRatio = q11EdgeS001G001082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G001082F02AtanRatio q11EdgeS001G001082F02AtanDown q11EdgeS001G001082F02AtanUp q11EdgeS001G001082F02AtanH0 q11EdgeS001G001082F02AtanP6 q11EdgeS001G001082F02AtanSeries
    q11EdgeS001G001082F02AtanDown_exact q11EdgeS001G001082F02AtanUp_exact q11EdgeS001G001082F02AtanH0_exact q11EdgeS001G001082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F02AtanDown = N3.frac (16332258911) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G001082F02AtanUp = N3.frac (510383091) (34359738368) := rfl
  have hBridge6 : q11EdgeS001G001082F02AtanH0 = N3.frac (8946837843137577869763329195022710529693232398501848361359489952566810972348905783916180992261483265693899759655154098643973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01dea48f3782f0c6
  have hBridge7 : q11EdgeS001G001082F02AtanP6 = N3.frac (360209425536385966410808384205184469290358796097099074834838970038758508887161960958485947770835098395073478650636670491521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a5921d150b891059
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (16332258911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16332258911 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G001082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16332258911 : Int) * (8946837843137577869763329195022710529693232398501848361359489952566810972348905783916180992261483265693899759655154098643973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (146122072088855726362398530706436120895955824936825715949784277852224265825997991090464487487951432108206574947968648814656201045693403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanH0) = N3.frac (146122072088855726362398530706436120895955824936825715949784277852224265825997991090464487487951432108206574947968648814656201045693403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16332258911 : Int) * (360209425536385966410808384205184469290358796097099074834838970038758508887161960958485947770835098395073478650636670491521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5883033600042830654648271919648635700966268293944078386221154621665575672149423630364466221548502121674500620191629017458514602193631 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanP6) = N3.frac (5883033600042830654648271919648635700966268293944078386221154621665575672149423630364466221548502121674500620191629017458514602193631) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5883033600042830654648271919648635700966268293944078386221154621665575672149423630364466221548502121674500620191629017458514602193631 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5883033600042830654648271919648635700966268293944078386221154621665575672149423630364466221548502121674500620191629017458514602193631 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanP6) / (13 : Rat)) = N3.frac (5883033600042830654648271919648635700966268293944078386221154621665575672149423630364466221548502121674500620191629017458514602193631) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((146122072088855726362398530706436120895955824936825715949784277852224265825997991090464487487951432108206574947968648814656201045693403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5883033600042830654648271919648635700966268293944078386221154621665575672149423630364466221548502121674500620191629017458514602193631 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2296459694929501898417799315314590615006871952354761027876422128453981492221881508958868865664435751769981736852578581376800897840031303730595936893078584308649 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanH0) - ((q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanP6) / (13 : Rat))) = N3.frac (2296459694929501898417799315314590615006871952354761027876422128453981492221881508958868865664435751769981736852578581376800897840031303730595936893078584308649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((146122072088855726362398530706436120895955824936825715949784277852224265825997991090464487487951432108206574947968648814656201045693403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5883033600042830654648271919648635700966268293944078386221154621665575672149423630364466221548502121674500620191629017458514602193631 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2296459694929501898417840084737438911823308664879164192921829824693258524685098021560397008103843747275740162603493912496504102129329231719686924399271786171479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanH0) + ((q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanP6) / (13 : Rat))) = N3.frac (2296459694929501898417840084737438911823308664879164192921829824693258524685098021560397008103843747275740162603493912496504102129329231719686924399271786171479) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((510383091 : Int) * 1099511627776 - (16332258911 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G001082F02AtanUp - q11EdgeS001G001082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2296459694929501898417840084737438911823308664879164192921829824693258524685098021560397008103843747275740162603493912496504102129329231719686924399271786171479 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2296459695070121061866823954800022959039341841121609796258173450183709249931422891535533350462162935688235158444388316608867863457654685784160465210893627149399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanH0) + ((q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G001082F02AtanUp - q11EdgeS001G001082F02AtanDown)) = N3.frac (2296459695070121061866823954800022959039341841121609796258173450183709249931422891535533350462162935688235158444388316608867863457654685784160465210893627149399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G001082F02AtanSeries.lo = N3.frac (2296459694929501898417799315314590615006871952354761027876422128453981492221881508958868865664435751769981736852578581376800897840031303730595936893078584308649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_144534e945b3e53a
  have hBridge52 : q11EdgeS001G001082F02AtanSeries.hi = N3.frac (2296459695070121061866823954800022959039341841121609796258173450183709249931422891535533350462162935688235158444388316608867863457654685784160465210893627149399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d814c9076abad90
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2296459694929501898417799315314590615006871952354761027876422128453981492221881508958868865664435751769981736852578581376800897840031303730595936893078584308649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2296459694929501898417799315314590615006871952354761027876422128453981492221881508958868865664435751769981736852578581376800897840031303730595936893078584308649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanH0) - ((q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanP6) / (13 : Rat))) = q11EdgeS001G001082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2296459695070121061866823954800022959039341841121609796258173450183709249931422891535533350462162935688235158444388316608867863457654685784160465210893627149399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2296459695070121061866823954800022959039341841121609796258173450183709249931422891535533350462162935688235158444388316608867863457654685784160465210893627149399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanH0) + ((q11EdgeS001G001082F02AtanDown * q11EdgeS001G001082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G001082F02AtanUp - q11EdgeS001G001082F02AtanDown)) = q11EdgeS001G001082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_98310a335e307c9a : q11EdgeS001G001082F02AtanShifted.lo = N3.frac (2296459694929501898417799315314590615006871952354761027876422128453981492221881508958868865664435751769981736852578581376800897840031303730595936893078584308649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eedeabeb6aec4a90 : q11EdgeS001G001082F02AtanShifted.hi = N3.frac (2296459695070121061866823954800022959039341841121609796258173450183709249931422891535533350462162935688235158444388316608867863457654685784160465210893627149399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F02AtanShifted_exact : atanS q11EdgeS001G001082F02AtanReduced = q11EdgeS001G001082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G001082F02AtanReduced q11EdgeS001G001082F02AtanRatio q11EdgeS001G001082F02AtanIndex q11EdgeS001G001082F02AtanSeries q11EdgeS001G001082F02AtanShifted
    q11EdgeS001G001082F02AtanIndex_exact q11EdgeS001G001082F02AtanRatio_exact q11EdgeS001G001082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F02AtanSeries.lo = N3.frac (2296459694929501898417799315314590615006871952354761027876422128453981492221881508958868865664435751769981736852578581376800897840031303730595936893078584308649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_144534e945b3e53a
  have hBridge5 : q11EdgeS001G001082F02AtanSeries.hi = N3.frac (2296459695070121061866823954800022959039341841121609796258173450183709249931422891535533350462162935688235158444388316608867863457654685784160465210893627149399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d814c9076abad90
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2296459694929501898417799315314590615006871952354761027876422128453981492221881508958868865664435751769981736852578581376800897840031303730595936893078584308649 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2296459694929501898417799315314590615006871952354761027876422128453981492221881508958868865664435751769981736852578581376800897840031303730595936893078584308649 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G001082F02AtanSeries.lo) = N3.frac (2296459694929501898417799315314590615006871952354761027876422128453981492221881508958868865664435751769981736852578581376800897840031303730595936893078584308649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2296459695070121061866823954800022959039341841121609796258173450183709249931422891535533350462162935688235158444388316608867863457654685784160465210893627149399 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2296459695070121061866823954800022959039341841121609796258173450183709249931422891535533350462162935688235158444388316608867863457654685784160465210893627149399 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G001082F02AtanSeries.hi) = N3.frac (2296459695070121061866823954800022959039341841121609796258173450183709249931422891535533350462162935688235158444388316608867863457654685784160465210893627149399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G001082F02AtanShifted.lo = N3.frac (2296459694929501898417799315314590615006871952354761027876422128453981492221881508958868865664435751769981736852578581376800897840031303730595936893078584308649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98310a335e307c9a
  have hBridge17 : q11EdgeS001G001082F02AtanShifted.hi = N3.frac (2296459695070121061866823954800022959039341841121609796258173450183709249931422891535533350462162935688235158444388316608867863457654685784160465210893627149399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eedeabeb6aec4a90
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2296459694929501898417799315314590615006871952354761027876422128453981492221881508958868865664435751769981736852578581376800897840031303730595936893078584308649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2296459694929501898417799315314590615006871952354761027876422128453981492221881508958868865664435751769981736852578581376800897840031303730595936893078584308649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G001082F02AtanSeries.lo) = q11EdgeS001G001082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2296459695070121061866823954800022959039341841121609796258173450183709249931422891535533350462162935688235158444388316608867863457654685784160465210893627149399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2296459695070121061866823954800022959039341841121609796258173450183709249931422891535533350462162935688235158444388316608867863457654685784160465210893627149399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G001082F02AtanSeries.hi) = q11EdgeS001G001082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G001082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_54e67f254cb38994 : q11EdgeS001G001082F02AtanPositive.lo = N3.frac (4588473103095089325457888251581685210508213569295754021213135127249659591688773237406190539392307431393369698267571635182078118035152163142239226967841869536449230803118655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_004fbf10c192d169 : q11EdgeS001G001082F02AtanPositive.hi = N3.frac (4588473103097771423164150585756545032410695968139584171093763819961816187646051973499219494213666984274379852402814055117389392496596951506254232617245119913953455442266093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F02AtanPositive_exact : atanP q11EdgeS001G001082F02AtanMagnitude = q11EdgeS001G001082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G001082F02AtanMagnitude q11EdgeS001G001082F02AtanReduced q11EdgeS001G001082F02AtanShifted q11EdgeS001G001082F02AtanPositive
    q11EdgeS001G001082F02AtanReduced_exact q11EdgeS001G001082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F02AtanMagnitude = N3.frac (981756464268549696509) (14583111590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt7 : (1 : Int) * 14583111590000000000 < (981756464268549696509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 967173352678549696508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G001082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G001082F02AtanShifted.lo = N3.frac (2296459694929501898417799315314590615006871952354761027876422128453981492221881508958868865664435751769981736852578581376800897840031303730595936893078584308649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98310a335e307c9a
  have hBridge24 : q11EdgeS001G001082F02AtanShifted.hi = N3.frac (2296459695070121061866823954800022959039341841121609796258173450183709249931422891535533350462162935688235158444388316608867863457654685784160465210893627149399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eedeabeb6aec4a90
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2296459695070121061866823954800022959039341841121609796258173450183709249931422891535533350462162935688235158444388316608867863457654685784160465210893627149399 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4588473103095089325457888251581685210508213569295754021213135127249659591688773237406190539392307431393369698267571635182078118035152163142239226967841869536449230803118655557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082F02AtanShifted.hi) = N3.frac (4588473103095089325457888251581685210508213569295754021213135127249659591688773237406190539392307431393369698267571635182078118035152163142239226967841869536449230803118655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2296459694929501898417799315314590615006871952354761027876422128453981492221881508958868865664435751769981736852578581376800897840031303730595936893078584308649 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4588473103097771423164150585756545032410695968139584171093763819961816187646051973499219494213666984274379852402814055117389392496596951506254232617245119913953455442266093499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082F02AtanShifted.lo) = N3.frac (4588473103097771423164150585756545032410695968139584171093763819961816187646051973499219494213666984274379852402814055117389392496596951506254232617245119913953455442266093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G001082F02AtanPositive.lo = N3.frac (4588473103095089325457888251581685210508213569295754021213135127249659591688773237406190539392307431393369698267571635182078118035152163142239226967841869536449230803118655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54e67f254cb38994
  have hBridge46 : q11EdgeS001G001082F02AtanPositive.hi = N3.frac (4588473103097771423164150585756545032410695968139584171093763819961816187646051973499219494213666984274379852402814055117389392496596951506254232617245119913953455442266093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_004fbf10c192d169
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4588473103095089325457888251581685210508213569295754021213135127249659591688773237406190539392307431393369698267571635182078118035152163142239226967841869536449230803118655557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4588473103095089325457888251581685210508213569295754021213135127249659591688773237406190539392307431393369698267571635182078118035152163142239226967841869536449230803118655557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082F02AtanShifted.hi) = q11EdgeS001G001082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4588473103097771423164150585756545032410695968139584171093763819961816187646051973499219494213666984274379852402814055117389392496596951506254232617245119913953455442266093499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4588473103097771423164150585756545032410695968139584171093763819961816187646051973499219494213666984274379852402814055117389392496596951506254232617245119913953455442266093499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082F02AtanShifted.lo) = q11EdgeS001G001082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G001082F02AtanValue_exact : atanI q11EdgeS001G001082F02AtanArgument = q11EdgeS001G001082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G001082F02AtanArgument q11EdgeS001G001082F02AtanMagnitude q11EdgeS001G001082F02AtanPositive q11EdgeS001G001082F02AtanValue
    q11EdgeS001G001082F02AtanMagnitude_exact q11EdgeS001G001082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F02AtanArgument = N3.frac (981756464268549696509) (14583111590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt7 : (0 : Int) * 14583111590000000000 ≤ (981756464268549696509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 981756464268549696509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G001082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082F02AtanPositive.lo = N3.frac (4588473103095089325457888251581685210508213569295754021213135127249659591688773237406190539392307431393369698267571635182078118035152163142239226967841869536449230803118655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54e67f254cb38994
  have hBridge10 : q11EdgeS001G001082F02AtanPositive.hi = N3.frac (4588473103097771423164150585756545032410695968139584171093763819961816187646051973499219494213666984274379852402814055117389392496596951506254232617245119913953455442266093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_004fbf10c192d169
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1710777768314 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4588473103095089325457888251581685210508213569295754021213135127249659591688773237406190539392307431393369698267571635182078118035152163142239226967841869536449230803118655557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2466141908050426068417709035631811852543104535727932800374172589644900973773348767626017408992637122255415850976268952338346225304990640932962643229213865920112748749737951232 rfl
  have hInt13 : (4588473103095089325457888251581685210508213569295754021213135127249659591688773237406190539392307431393369698267571635182078118035152163142239226967841869536449230803118655557 : Int) * 1099511627776 < ((1710777768314 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 482855690603208142277173562240172223688868283552264268471324603872905963407622538868320617183769932921817962754249915633857601117197509668781027276054972479887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G001082F02AtanPositive.lo) = N3.frac (1710777768314) 1099511627776 := root129_rdn_cert (1710777768314 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1710777768316 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4588473103097771423164150585756545032410695968139584171093763819961816187646051973499219494213666984274379852402814055117389392496596951506254232617245119913953455442266093499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2466141924263566815200223034379707264280080226163841745722882440529778113590566143064684664383255079503232828685202088714399405752765374796422758318901552825878453218101428223 rfl
  have hInt17 : (4588473103097771423164150585756545032410695968139584171093763819961816187646051973499219494213666984274379852402814055117389392496596951506254232617245119913953455442266093499 : Int) * 1099511627776 ≤ (1710777768316 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 482855674390067395494659563492276811951892593116355323122614752988028823590405163429653361793151975674000985045316779257804420669422775805320912186367285574121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G001082F02AtanPositive.hi) = N3.frac (1710777768316) 1099511627776 := root129_rup_cert (1710777768316 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G001082F02AtanValue.lo = N3.frac (855388884157) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G001082F02AtanValue.hi = N3.frac (427694442079) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1710777768314 : Int) * 549755813888 = (855388884157 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G001082F02AtanPositive.lo) = q11EdgeS001G001082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1710777768316 : Int) * 274877906944 = (427694442079 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G001082F02AtanPositive.hi) = q11EdgeS001G001082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G001082F02 : EV := ⟨⟨((3306438723413 : Rat) / 1099511627776), ((1653219361761 : Rat) / 549755813888)⟩, ⟨((874179306253 : Rat) / 549755813888), ((109272413283 : Rat) / 68719476736)⟩, ⟨((855388884157 : Rat) / 549755813888), ((427694442079 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G001082F02AtU_exact : edge q11EdgeS001G001082F02U q11EdgeS001G001082Y = q11EdgeS001G001082F02 := by
  refine q11Edge082_exact q11EdgeS001G001082F02U q11EdgeS001G001082Y q11EdgeS001G001082F02LogArgument q11EdgeS001G001082F02AtanArgument q11EdgeS001G001082F02LogValue q11EdgeS001G001082F02AtanValue q11EdgeS001G001082F02
    q11EdgeS001G001082F02LogArgument_exact q11EdgeS001G001082F02AtanArgument_exact q11EdgeS001G001082F02LogValue_exact q11EdgeS001G001082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F02U = N3.frac (981756464268549696509) (200202768009426205000) := rfl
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
  have hInt18 : (0 : Int) * 200202768009426205000 ≤ (981756464268549696509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 981756464268549696509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G001082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40040553601885241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40040553601885240 rfl
  have hInt22 : (0 : Int) * 40040553601885241 ≤ (2916622318000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2916622318000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G001082F02LogValue.lo = N3.frac (874179306253) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G001082F02LogValue.hi = N3.frac (109272413283) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (874179306253 : Int) * (549755813888 : Int) = (874179306253 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F02LogValue.lo) = N3.frac (874179306253) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (109272413283 : Int) * (68719476736 : Int) = (109272413283 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F02LogValue.hi) = N3.frac (109272413283) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G001082F02AtanValue.lo = N3.frac (855388884157) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G001082F02AtanValue.hi = N3.frac (427694442079) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((874179306253 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (324423492365 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F02LogValue.lo) - (1 : Rat)) = N3.frac (324423492365) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (22012527133930510597130027008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (981756464268549696509 : Int) * (324423492365 : Int) * (22012527133930510597130027008000 : Int) = (63700972157983445555002125730757 : Int) * 200202768009426205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F02LogValue.lo) - (1 : Rat))) = N3.frac (63700972157983445555002125730757) (22012527133930510597130027008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171972868233832114040078336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2916622318000000 : Int) * (855388884157 : Int) * (171972868233832114040078336 : Int) = (19490986797667365749421875 : Int) * 40040553601885241 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G001082Y * q11EdgeS001G001082F02AtanValue.lo) = N3.frac (19490986797667365749421875) (171972868233832114040078336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (22012527133930510597130027008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171972868233832114040078336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (22012527133930510597130027008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((63700972157983445555002125730757 : Int) * 171972868233832114040078336 + (19490986797667365749421875 : Int) * 22012527133930510597130027008000) * (22012527133930510597130027008000 : Int) = (66195818468084868370928125730757 : Int) * 22012527133930510597130027008000 * 171972868233832114040078336 := rfl
  have hBridge57 : ((q11EdgeS001G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F02AtanValue.lo)) = N3.frac (66195818468084868370928125730757) (22012527133930510597130027008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((109272413283 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (40552936547 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F02LogValue.hi) - (1 : Rat)) = N3.frac (40552936547) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13757829458706569123206266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (981756464268549696509 : Int) * (40552936547 : Int) * (13757829458706569123206266880000 : Int) = (39813107600089568610245584414423 : Int) * 200202768009426205000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS001G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F02LogValue.hi) - (1 : Rat))) = N3.frac (39813107600089568610245584414423) (13757829458706569123206266880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85986434116916057020039168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2916622318000000 : Int) * (427694442079 : Int) * (85986434116916057020039168 : Int) = (9745493398845075930640625 : Int) * 40040553601885241 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G001082Y * q11EdgeS001G001082F02AtanValue.hi) = N3.frac (9745493398845075930640625) (85986434116916057020039168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13757829458706569123206266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85986434116916057020039168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13757829458706569123206266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((39813107600089568610245584414423 : Int) * 85986434116916057020039168 + (9745493398845075930640625 : Int) * 13757829458706569123206266880000) * (13757829458706569123206266880000 : Int) = (41372386543904780759148084414423 : Int) * 13757829458706569123206266880000 * 85986434116916057020039168 := rfl
  have hBridge77 : ((q11EdgeS001G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F02AtanValue.hi)) = N3.frac (41372386543904780759148084414423) (13757829458706569123206266880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (22012527133930510597130027008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3306438723413 : Int) * 22012527133930510597130027008000 ≤ (66195818468084868370928125730757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1375192008006036223686640402432 rfl
  have hInt80 : (66195818468084868370928125730757 : Int) * 1099511627776 < ((3306438723413 : Int)+1) * 22012527133930510597130027008000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20637335125924474373443386605567 rfl
  have hBridge81 : (rdn ((q11EdgeS001G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F02AtanValue.lo))) = N3.frac (3306438723413) 1099511627776 := root129_rdn_cert (3306438723413 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13757829458706569123206266880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3306438723522 : Int)-1) * 13757829458706569123206266880000 < (41372386543904780759148084414423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1265592207834056039629217333247 rfl
  have hInt84 : (41372386543904780759148084414423 : Int) * 1099511627776 ≤ (3306438723522 : Int) * 13757829458706569123206266880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12492237250872513083577049546752 rfl
  have hBridge85 : (rup ((q11EdgeS001G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F02AtanValue.hi))) = N3.frac (3306438723522) 1099511627776 := root129_rup_cert (3306438723522 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G001082F02.g.lo = N3.frac (3306438723413) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3306438723413 : Int) * 1099511627776 = (3306438723413 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F02AtanValue.lo))) = q11EdgeS001G001082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G001082F02.g.hi = N3.frac (1653219361761) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3306438723522 : Int) * 549755813888 = (1653219361761 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G001082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F02AtanValue.hi))) = q11EdgeS001G001082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G001082F02.l.lo = N3.frac (874179306253) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (874179306253 : Int) * 549755813888 = (874179306253 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F02LogValue.lo) = q11EdgeS001G001082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G001082F02.l.hi = N3.frac (109272413283) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (109272413283 : Int) * 68719476736 = (109272413283 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F02LogValue.hi) = q11EdgeS001G001082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G001082F02.a.lo = N3.frac (855388884157) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (855388884157 : Int) * 549755813888 = (855388884157 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G001082F02AtanValue.lo = q11EdgeS001G001082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G001082F02.a.hi = N3.frac (427694442079) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (427694442079 : Int) * 274877906944 = (427694442079 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G001082F02AtanValue.hi = q11EdgeS001G001082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G001082F02_exact : edge (q11EdgeS001G001082X + frequencyEdge 2) q11EdgeS001G001082Y = q11EdgeS001G001082F02 := by
  rw [q11EdgeS001G001082F02U_exact]
  exact q11EdgeS001G001082F02AtU_exact

end Li2Lean.P0.Q11Data
end
