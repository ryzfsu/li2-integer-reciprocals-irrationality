/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G011.Coordinates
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
def q11EdgeS003G011082F00U : Rat := ((56847311503598604861 : Rat) / 19764773452254445000)
def q11EdgeS003G011082F00LogArgument : Rat := ((3255535191124040191457577984945612829321 : Rat) / 390646269618942091866053022258025000000)
def q11EdgeS003G011082F00AtanArgument : Rat := ((56847311503598604861 : Rat) / 4890640646875000000)
theorem q11EdgeS003G011082F00U_exact : q11EdgeS003G011082X + frequencyEdge 0 = q11EdgeS003G011082F00U := by
  have hBridge1 : q11EdgeS003G011082X = N3.frac (46964924777471382361) (19764773452254445000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46964924777471382361 : Int) * 2 + (1 : Int) * 19764773452254445000) * (19764773452254445000 : Int) = (56847311503598604861 : Int) * 19764773452254445000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G011082X + frequencyEdge 0) = N3.frac (56847311503598604861) (19764773452254445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G011082F00U = N3.frac (56847311503598604861) (19764773452254445000) := rfl
  have hInt9 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56847311503598604861 : Int) * 19764773452254445000 = (56847311503598604861 : Int) * 19764773452254445000 := rfl
  have hBridge12 : (q11EdgeS003G011082X + frequencyEdge 0) = q11EdgeS003G011082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G011082F00LogArgument_exact : q11EdgeS003G011082F00U ^ 2 + q11EdgeS003G011082Y ^ 2 = q11EdgeS003G011082F00LogArgument := by
  have hBridge1 : q11EdgeS003G011082F00U = N3.frac (56847311503598604861) (19764773452254445000) := rfl
  have hInt2 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56847311503598604861 : Int) * (56847311503598604861 : Int) * (390646269618942091866053022258025000000 : Int) = (3231616825187174273010312359945612829321 : Int) * 19764773452254445000 * 19764773452254445000 := rfl
  have hBridge6 : (q11EdgeS003G011082F00U * q11EdgeS003G011082F00U) = N3.frac (3231616825187174273010312359945612829321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F00U ^ 2) = (q11EdgeS003G011082F00U * q11EdgeS003G011082F00U) := pow_two q11EdgeS003G011082F00U
  have hBridge8 : (q11EdgeS003G011082F00U ^ 2) = N3.frac (3231616825187174273010312359945612829321) (390646269618942091866053022258025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt10 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (978128129375000 : Int) * (978128129375000 : Int) * (15625850784757683674642120890321 : Int) = (956734637474636737890625000000 : Int) * 3952954690450889 * 3952954690450889 := rfl
  have hBridge14 : (q11EdgeS003G011082Y * q11EdgeS003G011082Y) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G011082Y ^ 2) = (q11EdgeS003G011082Y * q11EdgeS003G011082Y) := pow_two q11EdgeS003G011082Y
  have hBridge16 : (q11EdgeS003G011082Y ^ 2) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := hBridge15.trans hBridge14
  have hInt17 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3231616825187174273010312359945612829321 : Int) * 15625850784757683674642120890321 + (956734637474636737890625000000 : Int) * 390646269618942091866053022258025000000) * (390646269618942091866053022258025000000 : Int) = (3255535191124040191457577984945612829321 : Int) * 390646269618942091866053022258025000000 * 15625850784757683674642120890321 := rfl
  have hBridge21 : ((q11EdgeS003G011082F00U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = N3.frac (3255535191124040191457577984945612829321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G011082F00LogArgument = N3.frac (3255535191124040191457577984945612829321) (390646269618942091866053022258025000000) := rfl
  have hInt23 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3255535191124040191457577984945612829321 : Int) * 390646269618942091866053022258025000000 = (3255535191124040191457577984945612829321 : Int) * 390646269618942091866053022258025000000 := rfl
  have hBridge26 : ((q11EdgeS003G011082F00U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = q11EdgeS003G011082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G011082F00AtanArgument_exact : q11EdgeS003G011082F00U / q11EdgeS003G011082Y = q11EdgeS003G011082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G011082F00U = N3.frac (56847311503598604861) (19764773452254445000) := rfl
  have hBridge2 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (978128129375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56847311503598604861 : Int) * 3952954690450889 * (4890640646875000000 : Int) = (56847311503598604861 : Int) * 19764773452254445000 * (978128129375000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G011082F00U / q11EdgeS003G011082Y) = N3.frac (56847311503598604861) (4890640646875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G011082F00AtanArgument = N3.frac (56847311503598604861) (4890640646875000000) := rfl
  have hInt10 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56847311503598604861 : Int) * 4890640646875000000 = (56847311503598604861 : Int) * 4890640646875000000 := rfl
  have hBridge13 : (q11EdgeS003G011082F00U / q11EdgeS003G011082Y) = q11EdgeS003G011082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G011082F00LogK : Int := 3
def q11EdgeS003G011082F00LogDown : Rat := ((1145377249079 : Rat) / 1099511627776)
def q11EdgeS003G011082F00LogUp : Rat := ((143172156135 : Rat) / 137438953472)
def q11EdgeS003G011082F00LogY : Rat := ((45865621303 : Rat) / 2244888876855)
theorem q11EdgeS003G011082F00LogK_exact : logRed q11EdgeS003G011082F00LogArgument = q11EdgeS003G011082F00LogK := by
  have hBridge1 : q11EdgeS003G011082F00LogArgument = N3.frac (3255535191124040191457577984945612829321) (390646269618942091866053022258025000000) := rfl
  have hInt2 : (390646269618942091866053022258025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (59644318575746990221210496960751825081 : Int) * 3255535191124040191457577984945612829321 + (-497058830904403149163342118650675938836 : Int) * 390646269618942091866053022258025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G011082F00LogArgument.num = (3255535191124040191457577984945612829321 : Int) ∧ q11EdgeS003G011082F00LogArgument.den = (390646269618942091866053022258025000000 : Nat) := N3.canonical hInt2 (59644318575746990221210496960751825081) (-497058830904403149163342118650675938836) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3255535191124040191457577984945612829321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3255535191124040191457577984945612829321 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3255535191124040191457577984945612829321 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 390646269618942091866053022258025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390646269618942091866053022258025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390646269618942091866053022258025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3125170156951536734928424178064200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3255535191124040191457577984945612829321 : Int) * 1 * (3125170156951536734928424178064200000000 : Int) = (3255535191124040191457577984945612829321 : Int) * 390646269618942091866053022258025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G011082F00LogArgument / pow2z (3 : Int)) = N3.frac (3255535191124040191457577984945612829321) (3125170156951536734928424178064200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3125170156951536734928424178064200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125170156951536734928424178064199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3255535191124040191457577984945612829321 : Int) * 3 ≤ (4 : Int) * 3125170156951536734928424178064200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2734075054434026365340962757419961512037 rfl
  have hBridge42 : (q11EdgeS003G011082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3125170156951536734928424178064200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125170156951536734928424178064199999999 rfl
  have hInt45 : (2 : Int) * 3125170156951536734928424178064200000000 ≤ (3255535191124040191457577984945612829321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3516265259469047104515885598708438487963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G011082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 128 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G011082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G011082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3255535191124040191457577984945612829321 : Int) - (Nat.log2 390646269618942091866053022258025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G011082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G011082F00LogDown_exact : rdn (q11EdgeS003G011082F00LogArgument / pow2z q11EdgeS003G011082F00LogK) = q11EdgeS003G011082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G011082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G011082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F00LogArgument = N3.frac (3255535191124040191457577984945612829321) (390646269618942091866053022258025000000) := rfl
  have hInt10 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125170156951536734928424178064200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3255535191124040191457577984945612829321 : Int) * 1 * (3125170156951536734928424178064200000000 : Int) = (3255535191124040191457577984945612829321 : Int) * 390646269618942091866053022258025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F00LogArgument / pow2z q11EdgeS003G011082F00LogK) = N3.frac (3255535191124040191457577984945612829321) (3125170156951536734928424178064200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125170156951536734928424178064200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1145377249079 : Int) * 3125170156951536734928424178064200000000 ≤ (3255535191124040191457577984945612829321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1906883861236161242407733343729770820096 rfl
  have hInt18 : (3255535191124040191457577984945612829321 : Int) * 1099511627776 < ((1145377249079 : Int)+1) * 3125170156951536734928424178064200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1218286295715375492520690834334429179903 rfl
  have hBridge19 : (rdn (q11EdgeS003G011082F00LogArgument / pow2z q11EdgeS003G011082F00LogK)) = N3.frac (1145377249079) 1099511627776 := root129_rdn_cert (1145377249079 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082F00LogDown = N3.frac (1145377249079) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1145377249079 : Int) * 1099511627776 = (1145377249079 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G011082F00LogArgument / pow2z q11EdgeS003G011082F00LogK)) = q11EdgeS003G011082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082F00LogUp_exact : rup (q11EdgeS003G011082F00LogArgument / pow2z q11EdgeS003G011082F00LogK) = q11EdgeS003G011082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G011082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G011082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F00LogArgument = N3.frac (3255535191124040191457577984945612829321) (390646269618942091866053022258025000000) := rfl
  have hInt10 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125170156951536734928424178064200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3255535191124040191457577984945612829321 : Int) * 1 * (3125170156951536734928424178064200000000 : Int) = (3255535191124040191457577984945612829321 : Int) * 390646269618942091866053022258025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F00LogArgument / pow2z q11EdgeS003G011082F00LogK) = N3.frac (3255535191124040191457577984945612829321) (3125170156951536734928424178064200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125170156951536734928424178064200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1145377249080 : Int)-1) * 3125170156951536734928424178064200000000 < (3255535191124040191457577984945612829321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1906883861236161242407733343729770820095 rfl
  have hInt18 : (3255535191124040191457577984945612829321 : Int) * 1099511627776 ≤ (1145377249080 : Int) * 3125170156951536734928424178064200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1218286295715375492520690834334429179904 rfl
  have hBridge19 : (rup (q11EdgeS003G011082F00LogArgument / pow2z q11EdgeS003G011082F00LogK)) = N3.frac (1145377249080) 1099511627776 := root129_rup_cert (1145377249080 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082F00LogUp = N3.frac (143172156135) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1145377249080 : Int) * 137438953472 = (143172156135 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G011082F00LogArgument / pow2z q11EdgeS003G011082F00LogK)) = q11EdgeS003G011082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082F00LogY_exact : logCoordinate q11EdgeS003G011082F00LogDown = q11EdgeS003G011082F00LogY := by
  have hBridge1 : q11EdgeS003G011082F00LogDown = N3.frac (1145377249079) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1145377249079 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (45865621303 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G011082F00LogDown - (1 : Rat)) = N3.frac (45865621303) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1145377249079 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2244888876855 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G011082F00LogDown + (1 : Rat)) = N3.frac (2244888876855) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45865621303 : Int) * 1099511627776 * (2244888876855 : Int) = (45865621303 : Int) * 1099511627776 * (2244888876855 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G011082F00LogDown - (1 : Rat)) / (q11EdgeS003G011082F00LogDown + (1 : Rat))) = N3.frac (45865621303) (2244888876855) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G011082F00LogDown = ((q11EdgeS003G011082F00LogDown - (1 : Rat)) / (q11EdgeS003G011082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G011082F00LogDown = N3.frac (45865621303) (2244888876855) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G011082F00LogY = N3.frac (45865621303) (2244888876855) := rfl
  have hInt23 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45865621303 : Int) * 2244888876855 = (45865621303 : Int) * 2244888876855 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G011082F00LogDown = q11EdgeS003G011082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G011082F00LogH0 : Rat := ((83440786967826874241936897821729006779912955035950640537258180231471511553422271579058749602275319975054512115787609179357556 : Rat) / 83429175413624963115801653424901719547493228343923778369980380256503161143902601662600309778475383710458777245521202724609375)
def q11EdgeS003G011082F00LogH1 : Rat := ((5519704039549810024860068047770242096910032356546053778250855663939435454895941162411569449057423109 : Rat) / 16554964547113839173996526963866584430654058387206491956579755685725225100843925683416568596405859375)
def q11EdgeS003G011082F00LogH2 : Rat := ((657200777812468947660238355471867347233387148844646827084562452020090268576 : Rat) / 3285024091361662794390210396602562372998931725720092455773536215517763109375)
def q11EdgeS003G011082F00LogH3 : Rat := ((93151928369857947762150795987120956939656503591389 : Rat) / 651851790447226742497630557656519117199745865799375)
def q11EdgeS003G011082F00LogH4 : Rat := ((2053841468913256621050428 : Rat) / 18478262254566778967200425)
def q11EdgeS003G011082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082F00LogP1 : Rat := ((2103655217510207417809 : Rat) / 5039526069427303354691025)
def q11EdgeS003G011082F00LogP2 : Rat := ((4425365274157918081712314728293327490360481 : Rat) / 25396823004437405551855736012591653916873215550625)
def q11EdgeS003G011082F00LogP3 : Rat := ((9309442748370793843842471912681986644105201118660592349589206129 : Rat) / 127987951611493355625592612854645287259698638664419186588579333072120640625)
def q11EdgeS003G011082F00LogP4 : Rat := ((19583857809722785465917682234027770834929314355581731282622060307529514073975326551361 : Rat) / 644998618718721006779085466124672120674833443657395790516094377365917861071841260392853321937890625)
def q11EdgeS003G011082F00LogP5 : Rat := ((41197684660401360492986788750837470668957001361638187542980188568983405647557225444788661267684452824588049 : Rat) / 3250487353777595965550713769801365696655580325087939417012222607396227057554646818023388692667872092615277035539787119140625)
def q11EdgeS003G011082F00LogP6 : Rat := ((86665724285193559625262177278453495034351630459335604411187802067216497891135942876585772260956327055342292366949777904451164641 : Rat) / 16380915757705964647191967334252099083122932621342630195783667173586459183565710187431395794493092025739540132828119495344388614391793054160400390625)
theorem q11EdgeS003G011082F00LogH6_exact : hsum (q11EdgeS003G011082F00LogY ^ 2) 6 0 = q11EdgeS003G011082F00LogH6 := by
  have hBridge1 : q11EdgeS003G011082F00LogY = N3.frac (45865621303) (2244888876855) := rfl
  have hInt2 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45865621303 : Int) * (45865621303 : Int) * (5039526069427303354691025 : Int) = (2103655217510207417809 : Int) * 2244888876855 * 2244888876855 := rfl
  have hBridge6 : (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) = N3.frac (2103655217510207417809) (5039526069427303354691025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F00LogY ^ 2) = (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) := pow_two q11EdgeS003G011082F00LogY
  have hBridge8 : (q11EdgeS003G011082F00LogY ^ 2) = N3.frac (2103655217510207417809) (5039526069427303354691025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G011082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G011082F00LogH5_exact : hsum (q11EdgeS003G011082F00LogY ^ 2) 5 1 = q11EdgeS003G011082F00LogH5 := by
  have hBridge1 : q11EdgeS003G011082F00LogY = N3.frac (45865621303) (2244888876855) := rfl
  have hInt2 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45865621303 : Int) * (45865621303 : Int) * (5039526069427303354691025 : Int) = (2103655217510207417809 : Int) * 2244888876855 * 2244888876855 := rfl
  have hBridge6 : (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) = N3.frac (2103655217510207417809) (5039526069427303354691025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F00LogY ^ 2) = (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) := pow_two q11EdgeS003G011082F00LogY
  have hBridge8 : (q11EdgeS003G011082F00LogY ^ 2) = N3.frac (2103655217510207417809) (5039526069427303354691025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2103655217510207417809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5039526069427303354691025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G011082F00LogY ^ 2) * q11EdgeS003G011082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082F00LogY ^ 2) * q11EdgeS003G011082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082F00LogY ^ 2) * q11EdgeS003G011082F00LogH6)) = q11EdgeS003G011082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F00LogY ^ 2) 5 0 q11EdgeS003G011082F00LogH6 q11EdgeS003G011082F00LogH5 q11EdgeS003G011082F00LogH6_exact hBridge32
theorem q11EdgeS003G011082F00LogH4_exact : hsum (q11EdgeS003G011082F00LogY ^ 2) 4 2 = q11EdgeS003G011082F00LogH4 := by
  have hBridge1 : q11EdgeS003G011082F00LogY = N3.frac (45865621303) (2244888876855) := rfl
  have hInt2 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45865621303 : Int) * (45865621303 : Int) * (5039526069427303354691025 : Int) = (2103655217510207417809 : Int) * 2244888876855 * 2244888876855 := rfl
  have hBridge6 : (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) = N3.frac (2103655217510207417809) (5039526069427303354691025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F00LogY ^ 2) = (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) := pow_two q11EdgeS003G011082F00LogY
  have hBridge8 : (q11EdgeS003G011082F00LogY ^ 2) = N3.frac (2103655217510207417809) (5039526069427303354691025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F00LogH4 = N3.frac (2053841468913256621050428) (18478262254566778967200425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55434786763700336901601275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2103655217510207417809 : Int) * (1 : Int) * (55434786763700336901601275 : Int) = (2103655217510207417809 : Int) * 5039526069427303354691025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G011082F00LogY ^ 2) * q11EdgeS003G011082F00LogH5) = N3.frac (2103655217510207417809) (55434786763700336901601275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55434786763700336901601275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18478262254566778967200425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55434786763700336901601275 + (2103655217510207417809 : Int) * 9) * (18478262254566778967200425 : Int) = (2053841468913256621050428 : Int) * 9 * 55434786763700336901601275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082F00LogY ^ 2) * q11EdgeS003G011082F00LogH5)) = N3.frac (2053841468913256621050428) (18478262254566778967200425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18478262254566778967200425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18478262254566778967200425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2053841468913256621050428 : Int) * 18478262254566778967200425 = (2053841468913256621050428 : Int) * 18478262254566778967200425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082F00LogY ^ 2) * q11EdgeS003G011082F00LogH5)) = q11EdgeS003G011082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F00LogY ^ 2) 4 1 q11EdgeS003G011082F00LogH5 q11EdgeS003G011082F00LogH4 q11EdgeS003G011082F00LogH5_exact hBridge32
theorem q11EdgeS003G011082F00LogH3_exact : hsum (q11EdgeS003G011082F00LogY ^ 2) 3 3 = q11EdgeS003G011082F00LogH3 := by
  have hBridge1 : q11EdgeS003G011082F00LogY = N3.frac (45865621303) (2244888876855) := rfl
  have hInt2 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45865621303 : Int) * (45865621303 : Int) * (5039526069427303354691025 : Int) = (2103655217510207417809 : Int) * 2244888876855 * 2244888876855 := rfl
  have hBridge6 : (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) = N3.frac (2103655217510207417809) (5039526069427303354691025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F00LogY ^ 2) = (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) := pow_two q11EdgeS003G011082F00LogY
  have hBridge8 : (q11EdgeS003G011082F00LogY ^ 2) = N3.frac (2103655217510207417809) (5039526069427303354691025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F00LogH3 = N3.frac (93151928369857947762150795987120956939656503591389) (651851790447226742497630557656519117199745865799375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F00LogH4 = N3.frac (2053841468913256621050428) (18478262254566778967200425) := rfl
  have hInt19 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18478262254566778967200425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93121684349603820356804365379502731028535123685625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2103655217510207417809 : Int) * (2053841468913256621050428 : Int) * (93121684349603820356804365379502731028535123685625 : Int) = (4320574322018200763775801088317987303054272252 : Int) * 5039526069427303354691025 * 18478262254566778967200425 := rfl
  have hBridge23 : ((q11EdgeS003G011082F00LogY ^ 2) * q11EdgeS003G011082F00LogH4) = N3.frac (4320574322018200763775801088317987303054272252) (93121684349603820356804365379502731028535123685625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93121684349603820356804365379502731028535123685625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (651851790447226742497630557656519117199745865799375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 93121684349603820356804365379502731028535123685625 + (4320574322018200763775801088317987303054272252 : Int) * 7) * (651851790447226742497630557656519117199745865799375 : Int) = (93151928369857947762150795987120956939656503591389 : Int) * 7 * 93121684349603820356804365379502731028535123685625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082F00LogY ^ 2) * q11EdgeS003G011082F00LogH4)) = N3.frac (93151928369857947762150795987120956939656503591389) (651851790447226742497630557656519117199745865799375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (651851790447226742497630557656519117199745865799375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (651851790447226742497630557656519117199745865799375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93151928369857947762150795987120956939656503591389 : Int) * 651851790447226742497630557656519117199745865799375 = (93151928369857947762150795987120956939656503591389 : Int) * 651851790447226742497630557656519117199745865799375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082F00LogY ^ 2) * q11EdgeS003G011082F00LogH4)) = q11EdgeS003G011082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F00LogY ^ 2) 3 2 q11EdgeS003G011082F00LogH4 q11EdgeS003G011082F00LogH3 q11EdgeS003G011082F00LogH4_exact hBridge32
theorem q11EdgeS003G011082F00LogH2_exact : hsum (q11EdgeS003G011082F00LogY ^ 2) 2 4 = q11EdgeS003G011082F00LogH2 := by
  have hBridge1 : q11EdgeS003G011082F00LogY = N3.frac (45865621303) (2244888876855) := rfl
  have hInt2 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45865621303 : Int) * (45865621303 : Int) * (5039526069427303354691025 : Int) = (2103655217510207417809 : Int) * 2244888876855 * 2244888876855 := rfl
  have hBridge6 : (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) = N3.frac (2103655217510207417809) (5039526069427303354691025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F00LogY ^ 2) = (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) := pow_two q11EdgeS003G011082F00LogY
  have hBridge8 : (q11EdgeS003G011082F00LogY ^ 2) = N3.frac (2103655217510207417809) (5039526069427303354691025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F00LogH2 = N3.frac (657200777812468947660238355471867347233387148844646827084562452020090268576) (3285024091361662794390210396602562372998931725720092455773536215517763109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F00LogH3 = N3.frac (93151928369857947762150795987120956939656503591389) (651851790447226742497630557656519117199745865799375) := rfl
  have hInt19 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (651851790447226742497630557656519117199745865799375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3285024091361662794390210396602562372998931725720092455773536215517763109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2103655217510207417809 : Int) * (93151928369857947762150795987120956939656503591389 : Int) * (3285024091361662794390210396602562372998931725720092455773536215517763109375 : Int) = (195959540136388782196276151354872633600803700628335929855208916537646701 : Int) * 5039526069427303354691025 * 651851790447226742497630557656519117199745865799375 := rfl
  have hBridge23 : ((q11EdgeS003G011082F00LogY ^ 2) * q11EdgeS003G011082F00LogH3) = N3.frac (195959540136388782196276151354872633600803700628335929855208916537646701) (3285024091361662794390210396602562372998931725720092455773536215517763109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3285024091361662794390210396602562372998931725720092455773536215517763109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3285024091361662794390210396602562372998931725720092455773536215517763109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3285024091361662794390210396602562372998931725720092455773536215517763109375 + (195959540136388782196276151354872633600803700628335929855208916537646701 : Int) * 5) * (3285024091361662794390210396602562372998931725720092455773536215517763109375 : Int) = (657200777812468947660238355471867347233387148844646827084562452020090268576 : Int) * 5 * 3285024091361662794390210396602562372998931725720092455773536215517763109375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082F00LogY ^ 2) * q11EdgeS003G011082F00LogH3)) = N3.frac (657200777812468947660238355471867347233387148844646827084562452020090268576) (3285024091361662794390210396602562372998931725720092455773536215517763109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3285024091361662794390210396602562372998931725720092455773536215517763109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3285024091361662794390210396602562372998931725720092455773536215517763109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (657200777812468947660238355471867347233387148844646827084562452020090268576 : Int) * 3285024091361662794390210396602562372998931725720092455773536215517763109375 = (657200777812468947660238355471867347233387148844646827084562452020090268576 : Int) * 3285024091361662794390210396602562372998931725720092455773536215517763109375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082F00LogY ^ 2) * q11EdgeS003G011082F00LogH3)) = q11EdgeS003G011082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F00LogY ^ 2) 2 3 q11EdgeS003G011082F00LogH3 q11EdgeS003G011082F00LogH2 q11EdgeS003G011082F00LogH3_exact hBridge32
theorem q11EdgeS003G011082F00LogH1_exact : hsum (q11EdgeS003G011082F00LogY ^ 2) 1 5 = q11EdgeS003G011082F00LogH1 := by
  have hBridge1 : q11EdgeS003G011082F00LogY = N3.frac (45865621303) (2244888876855) := rfl
  have hInt2 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45865621303 : Int) * (45865621303 : Int) * (5039526069427303354691025 : Int) = (2103655217510207417809 : Int) * 2244888876855 * 2244888876855 := rfl
  have hBridge6 : (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) = N3.frac (2103655217510207417809) (5039526069427303354691025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F00LogY ^ 2) = (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) := pow_two q11EdgeS003G011082F00LogY
  have hBridge8 : (q11EdgeS003G011082F00LogY ^ 2) = N3.frac (2103655217510207417809) (5039526069427303354691025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F00LogH1 = N3.frac (5519704039549810024860068047770242096910032356546053778250855663939435454895941162411569449057423109) (16554964547113839173996526963866584430654058387206491956579755685725225100843925683416568596405859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F00LogH2 = N3.frac (657200777812468947660238355471867347233387148844646827084562452020090268576) (3285024091361662794390210396602562372998931725720092455773536215517763109375) := rfl
  have hInt19 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3285024091361662794390210396602562372998931725720092455773536215517763109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16554964547113839173996526963866584430654058387206491956579755685725225100843925683416568596405859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2103655217510207417809 : Int) * (657200777812468947660238355471867347233387148844646827084562452020090268576 : Int) * (16554964547113839173996526963866584430654058387206491956579755685725225100843925683416568596405859375 : Int) = (1382523845196966861225726481380620025346227477223126057603768697693754614632601272713250255469984 : Int) * 5039526069427303354691025 * 3285024091361662794390210396602562372998931725720092455773536215517763109375 := rfl
  have hBridge23 : ((q11EdgeS003G011082F00LogY ^ 2) * q11EdgeS003G011082F00LogH2) = N3.frac (1382523845196966861225726481380620025346227477223126057603768697693754614632601272713250255469984) (16554964547113839173996526963866584430654058387206491956579755685725225100843925683416568596405859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16554964547113839173996526963866584430654058387206491956579755685725225100843925683416568596405859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16554964547113839173996526963866584430654058387206491956579755685725225100843925683416568596405859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16554964547113839173996526963866584430654058387206491956579755685725225100843925683416568596405859375 + (1382523845196966861225726481380620025346227477223126057603768697693754614632601272713250255469984 : Int) * 3) * (16554964547113839173996526963866584430654058387206491956579755685725225100843925683416568596405859375 : Int) = (5519704039549810024860068047770242096910032356546053778250855663939435454895941162411569449057423109 : Int) * 3 * 16554964547113839173996526963866584430654058387206491956579755685725225100843925683416568596405859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082F00LogY ^ 2) * q11EdgeS003G011082F00LogH2)) = N3.frac (5519704039549810024860068047770242096910032356546053778250855663939435454895941162411569449057423109) (16554964547113839173996526963866584430654058387206491956579755685725225100843925683416568596405859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16554964547113839173996526963866584430654058387206491956579755685725225100843925683416568596405859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16554964547113839173996526963866584430654058387206491956579755685725225100843925683416568596405859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5519704039549810024860068047770242096910032356546053778250855663939435454895941162411569449057423109 : Int) * 16554964547113839173996526963866584430654058387206491956579755685725225100843925683416568596405859375 = (5519704039549810024860068047770242096910032356546053778250855663939435454895941162411569449057423109 : Int) * 16554964547113839173996526963866584430654058387206491956579755685725225100843925683416568596405859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082F00LogY ^ 2) * q11EdgeS003G011082F00LogH2)) = q11EdgeS003G011082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F00LogY ^ 2) 1 4 q11EdgeS003G011082F00LogH2 q11EdgeS003G011082F00LogH1 q11EdgeS003G011082F00LogH2_exact hBridge32
theorem q11EdgeS003G011082F00LogH0_exact : hsum (q11EdgeS003G011082F00LogY ^ 2) 0 6 = q11EdgeS003G011082F00LogH0 := by
  have hBridge1 : q11EdgeS003G011082F00LogY = N3.frac (45865621303) (2244888876855) := rfl
  have hInt2 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45865621303 : Int) * (45865621303 : Int) * (5039526069427303354691025 : Int) = (2103655217510207417809 : Int) * 2244888876855 * 2244888876855 := rfl
  have hBridge6 : (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) = N3.frac (2103655217510207417809) (5039526069427303354691025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F00LogY ^ 2) = (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) := pow_two q11EdgeS003G011082F00LogY
  have hBridge8 : (q11EdgeS003G011082F00LogY ^ 2) = N3.frac (2103655217510207417809) (5039526069427303354691025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F00LogH0 = N3.frac (83440786967826874241936897821729006779912955035950640537258180231471511553422271579058749602275319975054512115787609179357556) (83429175413624963115801653424901719547493228343923778369980380256503161143902601662600309778475383710458777245521202724609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F00LogH1 = N3.frac (5519704039549810024860068047770242096910032356546053778250855663939435454895941162411569449057423109) (16554964547113839173996526963866584430654058387206491956579755685725225100843925683416568596405859375) := rfl
  have hInt19 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16554964547113839173996526963866584430654058387206491956579755685725225100843925683416568596405859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83429175413624963115801653424901719547493228343923778369980380256503161143902601662600309778475383710458777245521202724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2103655217510207417809 : Int) * (5519704039549810024860068047770242096910032356546053778250855663939435454895941162411569449057423109 : Int) * (83429175413624963115801653424901719547493228343923778369980380256503161143902601662600309778475383710458777245521202724609375 : Int) = (11611554201911126135244396827287232419726692026862167277799974968350409519669916458439823799936264595734870266406454748181 : Int) * 5039526069427303354691025 * 16554964547113839173996526963866584430654058387206491956579755685725225100843925683416568596405859375 := rfl
  have hBridge23 : ((q11EdgeS003G011082F00LogY ^ 2) * q11EdgeS003G011082F00LogH1) = N3.frac (11611554201911126135244396827287232419726692026862167277799974968350409519669916458439823799936264595734870266406454748181) (83429175413624963115801653424901719547493228343923778369980380256503161143902601662600309778475383710458777245521202724609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83429175413624963115801653424901719547493228343923778369980380256503161143902601662600309778475383710458777245521202724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83429175413624963115801653424901719547493228343923778369980380256503161143902601662600309778475383710458777245521202724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83429175413624963115801653424901719547493228343923778369980380256503161143902601662600309778475383710458777245521202724609375 + (11611554201911126135244396827287232419726692026862167277799974968350409519669916458439823799936264595734870266406454748181 : Int) * 1) * (83429175413624963115801653424901719547493228343923778369980380256503161143902601662600309778475383710458777245521202724609375 : Int) = (83440786967826874241936897821729006779912955035950640537258180231471511553422271579058749602275319975054512115787609179357556 : Int) * 1 * 83429175413624963115801653424901719547493228343923778369980380256503161143902601662600309778475383710458777245521202724609375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082F00LogY ^ 2) * q11EdgeS003G011082F00LogH1)) = N3.frac (83440786967826874241936897821729006779912955035950640537258180231471511553422271579058749602275319975054512115787609179357556) (83429175413624963115801653424901719547493228343923778369980380256503161143902601662600309778475383710458777245521202724609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83429175413624963115801653424901719547493228343923778369980380256503161143902601662600309778475383710458777245521202724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83429175413624963115801653424901719547493228343923778369980380256503161143902601662600309778475383710458777245521202724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83440786967826874241936897821729006779912955035950640537258180231471511553422271579058749602275319975054512115787609179357556 : Int) * 83429175413624963115801653424901719547493228343923778369980380256503161143902601662600309778475383710458777245521202724609375 = (83440786967826874241936897821729006779912955035950640537258180231471511553422271579058749602275319975054512115787609179357556 : Int) * 83429175413624963115801653424901719547493228343923778369980380256503161143902601662600309778475383710458777245521202724609375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082F00LogY ^ 2) * q11EdgeS003G011082F00LogH1)) = q11EdgeS003G011082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F00LogY ^ 2) 0 5 q11EdgeS003G011082F00LogH1 q11EdgeS003G011082F00LogH0 q11EdgeS003G011082F00LogH1_exact hBridge32
theorem q11EdgeS003G011082F00LogP0_exact : (q11EdgeS003G011082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G011082F00LogP0 := by
  have hBridge1 : q11EdgeS003G011082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G011082F00LogP1_exact : (q11EdgeS003G011082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G011082F00LogP1 := by
  have hBridge1 : q11EdgeS003G011082F00LogP1 = N3.frac (2103655217510207417809) (5039526069427303354691025) := rfl
  have hBridge2 : q11EdgeS003G011082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082F00LogY = N3.frac (45865621303) (2244888876855) := rfl
  have hInt4 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45865621303 : Int) * (45865621303 : Int) * (5039526069427303354691025 : Int) = (2103655217510207417809 : Int) * 2244888876855 * 2244888876855 := rfl
  have hBridge8 : (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) = N3.frac (2103655217510207417809) (5039526069427303354691025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F00LogY ^ 2) = (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) := pow_two q11EdgeS003G011082F00LogY
  have hBridge10 : (q11EdgeS003G011082F00LogY ^ 2) = N3.frac (2103655217510207417809) (5039526069427303354691025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2103655217510207417809 : Int) * (5039526069427303354691025 : Int) = (2103655217510207417809 : Int) * 1 * 5039526069427303354691025 := rfl
  have hBridge15 : (q11EdgeS003G011082F00LogP0 * (q11EdgeS003G011082F00LogY ^ 2)) = N3.frac (2103655217510207417809) (5039526069427303354691025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2103655217510207417809 : Int) * 5039526069427303354691025 = (2103655217510207417809 : Int) * 5039526069427303354691025 := rfl
  have hBridge19 : (q11EdgeS003G011082F00LogP0 * (q11EdgeS003G011082F00LogY ^ 2)) = q11EdgeS003G011082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F00LogY ^ 2) 0 q11EdgeS003G011082F00LogP0 q11EdgeS003G011082F00LogP1 q11EdgeS003G011082F00LogP0_exact hBridge19
theorem q11EdgeS003G011082F00LogP2_exact : (q11EdgeS003G011082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G011082F00LogP2 := by
  have hBridge1 : q11EdgeS003G011082F00LogP2 = N3.frac (4425365274157918081712314728293327490360481) (25396823004437405551855736012591653916873215550625) := rfl
  have hBridge2 : q11EdgeS003G011082F00LogP1 = N3.frac (2103655217510207417809) (5039526069427303354691025) := rfl
  have hBridge3 : q11EdgeS003G011082F00LogY = N3.frac (45865621303) (2244888876855) := rfl
  have hInt4 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45865621303 : Int) * (45865621303 : Int) * (5039526069427303354691025 : Int) = (2103655217510207417809 : Int) * 2244888876855 * 2244888876855 := rfl
  have hBridge8 : (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) = N3.frac (2103655217510207417809) (5039526069427303354691025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F00LogY ^ 2) = (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) := pow_two q11EdgeS003G011082F00LogY
  have hBridge10 : (q11EdgeS003G011082F00LogY ^ 2) = N3.frac (2103655217510207417809) (5039526069427303354691025) := hBridge9.trans hBridge8
  have hInt11 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25396823004437405551855736012591653916873215550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2103655217510207417809 : Int) * (2103655217510207417809 : Int) * (25396823004437405551855736012591653916873215550625 : Int) = (4425365274157918081712314728293327490360481 : Int) * 5039526069427303354691025 * 5039526069427303354691025 := rfl
  have hBridge15 : (q11EdgeS003G011082F00LogP1 * (q11EdgeS003G011082F00LogY ^ 2)) = N3.frac (4425365274157918081712314728293327490360481) (25396823004437405551855736012591653916873215550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25396823004437405551855736012591653916873215550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25396823004437405551855736012591653916873215550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4425365274157918081712314728293327490360481 : Int) * 25396823004437405551855736012591653916873215550625 = (4425365274157918081712314728293327490360481 : Int) * 25396823004437405551855736012591653916873215550625 := rfl
  have hBridge19 : (q11EdgeS003G011082F00LogP1 * (q11EdgeS003G011082F00LogY ^ 2)) = q11EdgeS003G011082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F00LogY ^ 2) 1 q11EdgeS003G011082F00LogP1 q11EdgeS003G011082F00LogP2 q11EdgeS003G011082F00LogP1_exact hBridge19
theorem q11EdgeS003G011082F00LogP3_exact : (q11EdgeS003G011082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G011082F00LogP3 := by
  have hBridge1 : q11EdgeS003G011082F00LogP3 = N3.frac (9309442748370793843842471912681986644105201118660592349589206129) (127987951611493355625592612854645287259698638664419186588579333072120640625) := rfl
  have hBridge2 : q11EdgeS003G011082F00LogP2 = N3.frac (4425365274157918081712314728293327490360481) (25396823004437405551855736012591653916873215550625) := rfl
  have hBridge3 : q11EdgeS003G011082F00LogY = N3.frac (45865621303) (2244888876855) := rfl
  have hInt4 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45865621303 : Int) * (45865621303 : Int) * (5039526069427303354691025 : Int) = (2103655217510207417809 : Int) * 2244888876855 * 2244888876855 := rfl
  have hBridge8 : (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) = N3.frac (2103655217510207417809) (5039526069427303354691025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F00LogY ^ 2) = (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) := pow_two q11EdgeS003G011082F00LogY
  have hBridge10 : (q11EdgeS003G011082F00LogY ^ 2) = N3.frac (2103655217510207417809) (5039526069427303354691025) := hBridge9.trans hBridge8
  have hInt11 : (25396823004437405551855736012591653916873215550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127987951611493355625592612854645287259698638664419186588579333072120640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4425365274157918081712314728293327490360481 : Int) * (2103655217510207417809 : Int) * (127987951611493355625592612854645287259698638664419186588579333072120640625 : Int) = (9309442748370793843842471912681986644105201118660592349589206129 : Int) * 25396823004437405551855736012591653916873215550625 * 5039526069427303354691025 := rfl
  have hBridge15 : (q11EdgeS003G011082F00LogP2 * (q11EdgeS003G011082F00LogY ^ 2)) = N3.frac (9309442748370793843842471912681986644105201118660592349589206129) (127987951611493355625592612854645287259698638664419186588579333072120640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127987951611493355625592612854645287259698638664419186588579333072120640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127987951611493355625592612854645287259698638664419186588579333072120640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9309442748370793843842471912681986644105201118660592349589206129 : Int) * 127987951611493355625592612854645287259698638664419186588579333072120640625 = (9309442748370793843842471912681986644105201118660592349589206129 : Int) * 127987951611493355625592612854645287259698638664419186588579333072120640625 := rfl
  have hBridge19 : (q11EdgeS003G011082F00LogP2 * (q11EdgeS003G011082F00LogY ^ 2)) = q11EdgeS003G011082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F00LogY ^ 2) 2 q11EdgeS003G011082F00LogP2 q11EdgeS003G011082F00LogP3 q11EdgeS003G011082F00LogP2_exact hBridge19
theorem q11EdgeS003G011082F00LogP4_exact : (q11EdgeS003G011082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G011082F00LogP4 := by
  have hBridge1 : q11EdgeS003G011082F00LogP4 = N3.frac (19583857809722785465917682234027770834929314355581731282622060307529514073975326551361) (644998618718721006779085466124672120674833443657395790516094377365917861071841260392853321937890625) := rfl
  have hBridge2 : q11EdgeS003G011082F00LogP3 = N3.frac (9309442748370793843842471912681986644105201118660592349589206129) (127987951611493355625592612854645287259698638664419186588579333072120640625) := rfl
  have hBridge3 : q11EdgeS003G011082F00LogY = N3.frac (45865621303) (2244888876855) := rfl
  have hInt4 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45865621303 : Int) * (45865621303 : Int) * (5039526069427303354691025 : Int) = (2103655217510207417809 : Int) * 2244888876855 * 2244888876855 := rfl
  have hBridge8 : (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) = N3.frac (2103655217510207417809) (5039526069427303354691025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F00LogY ^ 2) = (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) := pow_two q11EdgeS003G011082F00LogY
  have hBridge10 : (q11EdgeS003G011082F00LogY ^ 2) = N3.frac (2103655217510207417809) (5039526069427303354691025) := hBridge9.trans hBridge8
  have hInt11 : (127987951611493355625592612854645287259698638664419186588579333072120640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (644998618718721006779085466124672120674833443657395790516094377365917861071841260392853321937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9309442748370793843842471912681986644105201118660592349589206129 : Int) * (2103655217510207417809 : Int) * (644998618718721006779085466124672120674833443657395790516094377365917861071841260392853321937890625 : Int) = (19583857809722785465917682234027770834929314355581731282622060307529514073975326551361 : Int) * 127987951611493355625592612854645287259698638664419186588579333072120640625 * 5039526069427303354691025 := rfl
  have hBridge15 : (q11EdgeS003G011082F00LogP3 * (q11EdgeS003G011082F00LogY ^ 2)) = N3.frac (19583857809722785465917682234027770834929314355581731282622060307529514073975326551361) (644998618718721006779085466124672120674833443657395790516094377365917861071841260392853321937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (644998618718721006779085466124672120674833443657395790516094377365917861071841260392853321937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (644998618718721006779085466124672120674833443657395790516094377365917861071841260392853321937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19583857809722785465917682234027770834929314355581731282622060307529514073975326551361 : Int) * 644998618718721006779085466124672120674833443657395790516094377365917861071841260392853321937890625 = (19583857809722785465917682234027770834929314355581731282622060307529514073975326551361 : Int) * 644998618718721006779085466124672120674833443657395790516094377365917861071841260392853321937890625 := rfl
  have hBridge19 : (q11EdgeS003G011082F00LogP3 * (q11EdgeS003G011082F00LogY ^ 2)) = q11EdgeS003G011082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F00LogY ^ 2) 3 q11EdgeS003G011082F00LogP3 q11EdgeS003G011082F00LogP4 q11EdgeS003G011082F00LogP3_exact hBridge19
theorem q11EdgeS003G011082F00LogP5_exact : (q11EdgeS003G011082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G011082F00LogP5 := by
  have hBridge1 : q11EdgeS003G011082F00LogP5 = N3.frac (41197684660401360492986788750837470668957001361638187542980188568983405647557225444788661267684452824588049) (3250487353777595965550713769801365696655580325087939417012222607396227057554646818023388692667872092615277035539787119140625) := rfl
  have hBridge2 : q11EdgeS003G011082F00LogP4 = N3.frac (19583857809722785465917682234027770834929314355581731282622060307529514073975326551361) (644998618718721006779085466124672120674833443657395790516094377365917861071841260392853321937890625) := rfl
  have hBridge3 : q11EdgeS003G011082F00LogY = N3.frac (45865621303) (2244888876855) := rfl
  have hInt4 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45865621303 : Int) * (45865621303 : Int) * (5039526069427303354691025 : Int) = (2103655217510207417809 : Int) * 2244888876855 * 2244888876855 := rfl
  have hBridge8 : (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) = N3.frac (2103655217510207417809) (5039526069427303354691025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F00LogY ^ 2) = (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) := pow_two q11EdgeS003G011082F00LogY
  have hBridge10 : (q11EdgeS003G011082F00LogY ^ 2) = N3.frac (2103655217510207417809) (5039526069427303354691025) := hBridge9.trans hBridge8
  have hInt11 : (644998618718721006779085466124672120674833443657395790516094377365917861071841260392853321937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3250487353777595965550713769801365696655580325087939417012222607396227057554646818023388692667872092615277035539787119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19583857809722785465917682234027770834929314355581731282622060307529514073975326551361 : Int) * (2103655217510207417809 : Int) * (3250487353777595965550713769801365696655580325087939417012222607396227057554646818023388692667872092615277035539787119140625 : Int) = (41197684660401360492986788750837470668957001361638187542980188568983405647557225444788661267684452824588049 : Int) * 644998618718721006779085466124672120674833443657395790516094377365917861071841260392853321937890625 * 5039526069427303354691025 := rfl
  have hBridge15 : (q11EdgeS003G011082F00LogP4 * (q11EdgeS003G011082F00LogY ^ 2)) = N3.frac (41197684660401360492986788750837470668957001361638187542980188568983405647557225444788661267684452824588049) (3250487353777595965550713769801365696655580325087939417012222607396227057554646818023388692667872092615277035539787119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3250487353777595965550713769801365696655580325087939417012222607396227057554646818023388692667872092615277035539787119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3250487353777595965550713769801365696655580325087939417012222607396227057554646818023388692667872092615277035539787119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41197684660401360492986788750837470668957001361638187542980188568983405647557225444788661267684452824588049 : Int) * 3250487353777595965550713769801365696655580325087939417012222607396227057554646818023388692667872092615277035539787119140625 = (41197684660401360492986788750837470668957001361638187542980188568983405647557225444788661267684452824588049 : Int) * 3250487353777595965550713769801365696655580325087939417012222607396227057554646818023388692667872092615277035539787119140625 := rfl
  have hBridge19 : (q11EdgeS003G011082F00LogP4 * (q11EdgeS003G011082F00LogY ^ 2)) = q11EdgeS003G011082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F00LogY ^ 2) 4 q11EdgeS003G011082F00LogP4 q11EdgeS003G011082F00LogP5 q11EdgeS003G011082F00LogP4_exact hBridge19
theorem q11EdgeS003G011082F00LogP6_exact : (q11EdgeS003G011082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G011082F00LogP6 := by
  have hBridge1 : q11EdgeS003G011082F00LogP6 = N3.frac (86665724285193559625262177278453495034351630459335604411187802067216497891135942876585772260956327055342292366949777904451164641) (16380915757705964647191967334252099083122932621342630195783667173586459183565710187431395794493092025739540132828119495344388614391793054160400390625) := rfl
  have hBridge2 : q11EdgeS003G011082F00LogP5 = N3.frac (41197684660401360492986788750837470668957001361638187542980188568983405647557225444788661267684452824588049) (3250487353777595965550713769801365696655580325087939417012222607396227057554646818023388692667872092615277035539787119140625) := rfl
  have hBridge3 : q11EdgeS003G011082F00LogY = N3.frac (45865621303) (2244888876855) := rfl
  have hInt4 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45865621303 : Int) * (45865621303 : Int) * (5039526069427303354691025 : Int) = (2103655217510207417809 : Int) * 2244888876855 * 2244888876855 := rfl
  have hBridge8 : (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) = N3.frac (2103655217510207417809) (5039526069427303354691025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F00LogY ^ 2) = (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) := pow_two q11EdgeS003G011082F00LogY
  have hBridge10 : (q11EdgeS003G011082F00LogY ^ 2) = N3.frac (2103655217510207417809) (5039526069427303354691025) := hBridge9.trans hBridge8
  have hInt11 : (3250487353777595965550713769801365696655580325087939417012222607396227057554646818023388692667872092615277035539787119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16380915757705964647191967334252099083122932621342630195783667173586459183565710187431395794493092025739540132828119495344388614391793054160400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41197684660401360492986788750837470668957001361638187542980188568983405647557225444788661267684452824588049 : Int) * (2103655217510207417809 : Int) * (16380915757705964647191967334252099083122932621342630195783667173586459183565710187431395794493092025739540132828119495344388614391793054160400390625 : Int) = (86665724285193559625262177278453495034351630459335604411187802067216497891135942876585772260956327055342292366949777904451164641 : Int) * 3250487353777595965550713769801365696655580325087939417012222607396227057554646818023388692667872092615277035539787119140625 * 5039526069427303354691025 := rfl
  have hBridge15 : (q11EdgeS003G011082F00LogP5 * (q11EdgeS003G011082F00LogY ^ 2)) = N3.frac (86665724285193559625262177278453495034351630459335604411187802067216497891135942876585772260956327055342292366949777904451164641) (16380915757705964647191967334252099083122932621342630195783667173586459183565710187431395794493092025739540132828119495344388614391793054160400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16380915757705964647191967334252099083122932621342630195783667173586459183565710187431395794493092025739540132828119495344388614391793054160400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16380915757705964647191967334252099083122932621342630195783667173586459183565710187431395794493092025739540132828119495344388614391793054160400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86665724285193559625262177278453495034351630459335604411187802067216497891135942876585772260956327055342292366949777904451164641 : Int) * 16380915757705964647191967334252099083122932621342630195783667173586459183565710187431395794493092025739540132828119495344388614391793054160400390625 = (86665724285193559625262177278453495034351630459335604411187802067216497891135942876585772260956327055342292366949777904451164641 : Int) * 16380915757705964647191967334252099083122932621342630195783667173586459183565710187431395794493092025739540132828119495344388614391793054160400390625 := rfl
  have hBridge19 : (q11EdgeS003G011082F00LogP5 * (q11EdgeS003G011082F00LogY ^ 2)) = q11EdgeS003G011082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F00LogY ^ 2) 5 q11EdgeS003G011082F00LogP5 q11EdgeS003G011082F00LogP6 q11EdgeS003G011082F00LogP5_exact hBridge19
def q11EdgeS003G011082F00LogPositive : QI := ⟨((582826235545 : Rat) / 274877906944), ((1165652471091 : Rat) / 549755813888)⟩
theorem q11EdgeS003G011082F00LogPositive_exact : logPos q11EdgeS003G011082F00LogArgument q11EdgeS003G011082F00LogK = q11EdgeS003G011082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G011082F00LogArgument q11EdgeS003G011082F00LogK q11EdgeS003G011082F00LogDown q11EdgeS003G011082F00LogUp q11EdgeS003G011082F00LogY q11EdgeS003G011082F00LogH0 q11EdgeS003G011082F00LogP6 q11EdgeS003G011082F00LogPositive
    q11EdgeS003G011082F00LogDown_exact q11EdgeS003G011082F00LogUp_exact q11EdgeS003G011082F00LogY_exact q11EdgeS003G011082F00LogH0_exact q11EdgeS003G011082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F00LogDown = N3.frac (1145377249079) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G011082F00LogUp = N3.frac (143172156135) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G011082F00LogY = N3.frac (45865621303) (2244888876855) := rfl
  have hBridge7 : q11EdgeS003G011082F00LogH0 = N3.frac (83440786967826874241936897821729006779912955035950640537258180231471511553422271579058749602275319975054512115787609179357556) (83429175413624963115801653424901719547493228343923778369980380256503161143902601662600309778475383710458777245521202724609375) := rfl
  have hBridge8 : q11EdgeS003G011082F00LogP6 = N3.frac (86665724285193559625262177278453495034351630459335604411187802067216497891135942876585772260956327055342292366949777904451164641) (16380915757705964647191967334252099083122932621342630195783667173586459183565710187431395794493092025739540132828119495344388614391793054160400390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1145377249079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1145377249078 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G011082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2244888876855 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2244888876854 rfl
  have hInt15 : (0 : Int) * 2244888876855 ≤ (45865621303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45865621303 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G011082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83429175413624963115801653424901719547493228343923778369980380256503161143902601662600309778475383710458777245521202724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (187289227891231323513222775059979585283730272207709102488713198482407198230092588477867265077376677992036966967474723363537105712353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45865621303 : Int) * (83440786967826874241936897821729006779912955035950640537258180231471511553422271579058749602275319975054512115787609179357556 : Int) * (187289227891231323513222775059979585283730272207709102488713198482407198230092588477867265077376677992036966967474723363537105712353515625 : Int) = (3827063536290645058846882956714028229657807062982578829482164156435593231342255161891128434446661693119001659484139770200180268327615468 : Int) * 2244888876855 * 83429175413624963115801653424901719547493228343923778369980380256503161143902601662600309778475383710458777245521202724609375 := rfl
  have hBridge21 : (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogH0) = N3.frac (3827063536290645058846882956714028229657807062982578829482164156435593231342255161891128434446661693119001659484139770200180268327615468) (187289227891231323513222775059979585283730272207709102488713198482407198230092588477867265077376677992036966967474723363537105712353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (187289227891231323513222775059979585283730272207709102488713198482407198230092588477867265077376677992036966967474723363537105712353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (187289227891231323513222775059979585283730272207709102488713198482407198230092588477867265077376677992036966967474723363537105712353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3827063536290645058846882956714028229657807062982578829482164156435593231342255161891128434446661693119001659484139770200180268327615468 : Int) * (187289227891231323513222775059979585283730272207709102488713198482407198230092588477867265077376677992036966967474723363537105712353515625 : Int) = (7654127072581290117693765913428056459315614125965157658964328312871186462684510323782256868893323386238003318968279540400360536655230936 : Int) * 1 * 187289227891231323513222775059979585283730272207709102488713198482407198230092588477867265077376677992036966967474723363537105712353515625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogH0)) = N3.frac (7654127072581290117693765913428056459315614125965157658964328312871186462684510323782256868893323386238003318968279540400360536655230936) (187289227891231323513222775059979585283730272207709102488713198482407198230092588477867265077376677992036966967474723363537105712353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16380915757705964647191967334252099083122932621342630195783667173586459183565710187431395794493092025739540132828119495344388614391793054160400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (36773335577172914288169111878567043082138015498219698102344405357865638678831127416753297642464567751718592999548714688665393957988641998283731417927259521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45865621303 : Int) * (86665724285193559625262177278453495034351630459335604411187802067216497891135942876585772260956327055342292366949777904451164641 : Int) * (36773335577172914288169111878567043082138015498219698102344405357865638678831127416753297642464567751718592999548714688665393957988641998283731417927259521484375 : Int) = (3974977290014898175826825615142799184742362858788486772908156026027872443588739276469323496118824989342142704742426026585514035481409947223 : Int) * 2244888876855 * 16380915757705964647191967334252099083122932621342630195783667173586459183565710187431395794493092025739540132828119495344388614391793054160400390625 := rfl
  have hBridge31 : (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogP6) = N3.frac (3974977290014898175826825615142799184742362858788486772908156026027872443588739276469323496118824989342142704742426026585514035481409947223) (36773335577172914288169111878567043082138015498219698102344405357865638678831127416753297642464567751718592999548714688665393957988641998283731417927259521484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2244888876855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (45865621303 : Int) * (45865621303 : Int) * (5039526069427303354691025 : Int) = (2103655217510207417809 : Int) * 2244888876855 * 2244888876855 := rfl
  have hBridge36 : (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) = N3.frac (2103655217510207417809) (5039526069427303354691025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G011082F00LogY ^ 2) = (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogY) := pow_two q11EdgeS003G011082F00LogY
  have hBridge38 : (q11EdgeS003G011082F00LogY ^ 2) = N3.frac (2103655217510207417809) (5039526069427303354691025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5039526069427303354691025 - (2103655217510207417809 : Int) * 1) * (5039526069427303354691025 : Int) = (5037422414209793147273216 : Int) * 1 * 5039526069427303354691025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G011082F00LogY ^ 2)) = N3.frac (5037422414209793147273216) (5039526069427303354691025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (36773335577172914288169111878567043082138015498219698102344405357865638678831127416753297642464567751718592999548714688665393957988641998283731417927259521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5039526069427303354691025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (36757985241013037130937622307068809740295415353739654826505271235431023210707492077236364545224834236898022028348197525116047823135330575775299744563200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5037422414209793147273216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3974977290014898175826825615142799184742362858788486772908156026027872443588739276469323496118824989342142704742426026585514035481409947223 : Int) * 5039526069427303354691025 * (36757985241013037130937622307068809740295415353739654826505271235431023210707492077236364545224834236898022028348197525116047823135330575775299744563200000000000 : Int) = (3974977290014898175826825615142799184742362858788486772908156026027872443588739276469323496118824989342142704742426026585514035481409947223 : Int) * 36773335577172914288169111878567043082138015498219698102344405357865638678831127416753297642464567751718592999548714688665393957988641998283731417927259521484375 * (5037422414209793147273216 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogP6) / ((1 : Rat) - (q11EdgeS003G011082F00LogY ^ 2))) = N3.frac (3974977290014898175826825615142799184742362858788486772908156026027872443588739276469323496118824989342142704742426026585514035481409947223) (36757985241013037130937622307068809740295415353739654826505271235431023210707492077236364545224834236898022028348197525116047823135330575775299744563200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36757985241013037130937622307068809740295415353739654826505271235431023210707492077236364545224834236898022028348197525116047823135330575775299744563200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18378992620506518565468811153534404870147707676869827413252635617715511605353746038618182272612417118449011014174098762558023911567665287887649872281600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3974977290014898175826825615142799184742362858788486772908156026027872443588739276469323496118824989342142704742426026585514035481409947223 : Int) * (18378992620506518565468811153534404870147707676869827413252635617715511605353746038618182272612417118449011014174098762558023911567665287887649872281600000000000 : Int) = (3974977290014898175826825615142799184742362858788486772908156026027872443588739276469323496118824989342142704742426026585514035481409947223 : Int) * 1 * 36757985241013037130937622307068809740295415353739654826505271235431023210707492077236364545224834236898022028348197525116047823135330575775299744563200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogP6) / ((1 : Rat) - (q11EdgeS003G011082F00LogY ^ 2)))) = N3.frac (3974977290014898175826825615142799184742362858788486772908156026027872443588739276469323496118824989342142704742426026585514035481409947223) (18378992620506518565468811153534404870147707676869827413252635617715511605353746038618182272612417118449011014174098762558023911567665287887649872281600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G011082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G011082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G011082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G011082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((143172156135 : Int) * 1099511627776 - (1145377249079 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G011082F00LogUp - q11EdgeS003G011082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1145377249079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1145377249079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1145377249079 : Int) = (1 : Int) * 1099511627776 * (1145377249079 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G011082F00LogUp - q11EdgeS003G011082F00LogDown) / q11EdgeS003G011082F00LogDown) = N3.frac (1) (1145377249079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (187289227891231323513222775059979585283730272207709102488713198482407198230092588477867265077376677992036966967474723363537105712353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (18378992620506518565468811153534404870147707676869827413252635617715511605353746038618182272612417118449011014174098762558023911567665287887649872281600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (28881274117938814888593846098411207653089254920795443077968427399267232522698743774971429285533798328991303022273583769734037575320616880966306942156800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7654127072581290117693765913428056459315614125965157658964328312871186462684510323782256868893323386238003318968279540400360536655230936 : Int) * 18378992620506518565468811153534404870147707676869827413252635617715511605353746038618182272612417118449011014174098762558023911567665287887649872281600000000000 - (3974977290014898175826825615142799184742362858788486772908156026027872443588739276469323496118824989342142704742426026585514035481409947223 : Int) * 187289227891231323513222775059979585283730272207709102488713198482407198230092588477867265077376677992036966967474723363537105712353515625) * (28881274117938814888593846098411207653089254920795443077968427399267232522698743774971429285533798328991303022273583769734037575320616880966306942156800000000000 : Int) = (1180318508468295278078240259658905786907450962874425538065494709478345493061461825844658248704088094954191681570068218733307158620496748300532993060304452758757 : Int) * 187289227891231323513222775059979585283730272207709102488713198482407198230092588477867265077376677992036966967474723363537105712353515625 * 18378992620506518565468811153534404870147707676869827413252635617715511605353746038618182272612417118449011014174098762558023911567665287887649872281600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogP6) / ((1 : Rat) - (q11EdgeS003G011082F00LogY ^ 2))))) = N3.frac (1180318508468295278078240259658905786907450962874425538065494709478345493061461825844658248704088094954191681570068218733307158620496748300532993060304452758757) (28881274117938814888593846098411207653089254920795443077968427399267232522698743774971429285533798328991303022273583769734037575320616880966306942156800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G011082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (28881274117938814888593846098411207653089254920795443077968427399267232522698743774971429285533798328991303022273583769734037575320616880966306942156800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (282043692557996239146424278304796949737199755085892998808285423820969067604479919677455364116540999306555693576890466501308960696490399228186591232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1180318508468295278078240259658905786907450962874425538065494709478345493061461825844658248704088094954191681570068218733307158620496748300532993060304452758757 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 28881274117938814888593846098411207653089254920795443077968427399267232522698743774971429285533798328991303022273583769734037575320616880966306942156800000000000) * (282043692557996239146424278304796949737199755085892998808285423820969067604479919677455364116540999306555693576890466501308960696490399228186591232000000000000000000000 : Int) = (598019918808134063015332874846347671827714674580615072702410977130456251651552694133907825147229767471778977801057048350732685204791515222030554454565509397110454023357 : Int) * 28881274117938814888593846098411207653089254920795443077968427399267232522698743774971429285533798328991303022273583769734037575320616880966306942156800000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogP6) / ((1 : Rat) - (q11EdgeS003G011082F00LogY ^ 2))))) + ((q11EdgeS003G011082F00LogK : Rat) * L2.lo)) = N3.frac (598019918808134063015332874846347671827714674580615072702410977130456251651552694133907825147229767471778977801057048350732685204791515222030554454565509397110454023357) (282043692557996239146424278304796949737199755085892998808285423820969067604479919677455364116540999306555693576890466501308960696490399228186591232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (187289227891231323513222775059979585283730272207709102488713198482407198230092588477867265077376677992036966967474723363537105712353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (18378992620506518565468811153534404870147707676869827413252635617715511605353746038618182272612417118449011014174098762558023911567665287887649872281600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (40433783765114340844031384537775690714324956889113620309155798358974125531778241284960000999747317660587824231183017277627652605448863633352829719019520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7654127072581290117693765913428056459315614125965157658964328312871186462684510323782256868893323386238003318968279540400360536655230936 : Int) * 18378992620506518565468811153534404870147707676869827413252635617715511605353746038618182272612417118449011014174098762558023911567665287887649872281600000000000 + (3974977290014898175826825615142799184742362858788486772908156026027872443588739276469323496118824989342142704742426026585514035481409947223 : Int) * 187289227891231323513222775059979585283730272207709102488713198482407198230092588477867265077376677992036966967474723363537105712353515625) * (40433783765114340844031384537775690714324956889113620309155798358974125531778241284960000999747317660587824231183017277627652605448863633352829719019520000000000 : Int) = (1652445911855613389327026263598533653644069380730824069704558989848353032086842442697044186937513785752333377581018336179735449969562122137722452040544437630041 : Int) * 187289227891231323513222775059979585283730272207709102488713198482407198230092588477867265077376677992036966967474723363537105712353515625 * 18378992620506518565468811153534404870147707676869827413252635617715511605353746038618182272612417118449011014174098762558023911567665287887649872281600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogP6) / ((1 : Rat) - (q11EdgeS003G011082F00LogY ^ 2))))) = N3.frac (1652445911855613389327026263598533653644069380730824069704558989848353032086842442697044186937513785752333377581018336179735449969562122137722452040544437630041) (40433783765114340844031384537775690714324956889113620309155798358974125531778241284960000999747317660587824231183017277627652605448863633352829719019520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (40433783765114340844031384537775690714324956889113620309155798358974125531778241284960000999747317660587824231183017277627652605448863633352829719019520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1145377249079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (40433783765114340844031384537775690714324956889113620309155798358974125531778241284960000999747317660587824231183017277627652605448863633352829719019520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1652445911855613389327026263598533653644069380730824069704558989848353032086842442697044186937513785752333377581018336179735449969562122137722452040544437630041 : Int) * 1145377249079 + (1 : Int) * 40433783765114340844031384537775690714324956889113620309155798358974125531778241284960000999747317660587824231183017277627652605448863633352829719019520000000000) * (40433783765114340844031384537775690714324956889113620309155798358974125531778241284960000999747317660587824231183017277627652605448863633352829719019520000000000 : Int) = (1652445911890915106553928773151616357038226074990591558802460557011768528349300770369871948333712609542177670691462443731113862918175490293167983811424437630041 : Int) * 40433783765114340844031384537775690714324956889113620309155798358974125531778241284960000999747317660587824231183017277627652605448863633352829719019520000000000 * 1145377249079 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogP6) / ((1 : Rat) - (q11EdgeS003G011082F00LogY ^ 2))))) + ((q11EdgeS003G011082F00LogUp - q11EdgeS003G011082F00LogDown) / q11EdgeS003G011082F00LogDown)) = N3.frac (1652445911890915106553928773151616357038226074990591558802460557011768528349300770369871948333712609542177670691462443731113862918175490293167983811424437630041) (40433783765114340844031384537775690714324956889113620309155798358974125531778241284960000999747317660587824231183017277627652605448863633352829719019520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G011082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (40433783765114340844031384537775690714324956889113620309155798358974125531778241284960000999747317660587824231183017277627652605448863633352829719019520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1974305847905973674024969948133578648160398285601250991657997966746783473231359437742187548815786995145889855038233265509162724875432794597306138624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1652445911890915106553928773151616357038226074990591558802460557011768528349300770369871948333712609542177670691462443731113862918175490293167983811424437630041 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 40433783765114340844031384537775690714324956889113620309155798358974125531778241284960000999747317660587824231183017277627652605448863633352829719019520000000000) * (1974305847905973674024969948133578648160398285601250991657997966746783473231359437742187548815786995145889855038233265509162724875432794597306138624000000000000000000000 : Int) = (4186139431658662157775576889594574878472708233811362290052313501749591500769400187514711845207528489512471854348249381935902591040133824059355714743645323331913787985621 : Int) * 40433783765114340844031384537775690714324956889113620309155798358974125531778241284960000999747317660587824231183017277627652605448863633352829719019520000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogP6) / ((1 : Rat) - (q11EdgeS003G011082F00LogY ^ 2))))) + ((q11EdgeS003G011082F00LogUp - q11EdgeS003G011082F00LogDown) / q11EdgeS003G011082F00LogDown)) + ((q11EdgeS003G011082F00LogK : Rat) * L2.hi)) = N3.frac (4186139431658662157775576889594574878472708233811362290052313501749591500769400187514711845207528489512471854348249381935902591040133824059355714743645323331913787985621) (1974305847905973674024969948133578648160398285601250991657997966746783473231359437742187548815786995145889855038233265509162724875432794597306138624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (282043692557996239146424278304796949737199755085892998808285423820969067604479919677455364116540999306555693576890466501308960696490399228186591232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2331304942180 : Int) * 282043692557996239146424278304796949737199755085892998808285423820969067604479919677455364116540999306555693576890466501308960696490399228186591232000000000000000000000 ≤ (598019918808134063015332874846347671827714674580615072702410977130456251651552694133907825147229767471778977801057048350732685204791515222030554454565509397110454023357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49722855309103381680533215995577652586270201891817818557575935723620832390117452331127320008438715315177934524717360920268114895639285978076106283539694087663393964032 rfl
  have hInt114 : (598019918808134063015332874846347671827714674580615072702410977130456251651552694133907825147229767471778977801057048350732685204791515222030554454565509397110454023357 : Int) * 1099511627776 < ((2331304942180 : Int)+1) * 282043692557996239146424278304796949737199755085892998808285423820969067604479919677455364116540999306555693576890466501308960696490399228186591232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232320837248892857465891062309219297150929553194075180250709488097348235214362467346328044108102283991377759052173105581040845800851113250110484948460305912336606035967 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogP6) / ((1 : Rat) - (q11EdgeS003G011082F00LogY ^ 2))))) + ((q11EdgeS003G011082F00LogK : Rat) * L2.lo))) = N3.frac (2331304942180) 1099511627776 := root129_rdn_cert (2331304942180 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1974305847905973674024969948133578648160398285601250991657997966746783473231359437742187548815786995145889855038233265509162724875432794597306138624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2331304942182 : Int)-1) * 1974305847905973674024969948133578648160398285601250991657997966746783473231359437742187548815786995145889855038233265509162724875432794597306138624000000000000000000000 < (4186139431658662157775576889594574878472708233811362290052313501749591500769400187514711845207528489512471854348249381935902591040133824059355714743645323331913787985621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269000658986374691762922114051343721492984130964407310530369224657181343881240195271778295151997068125986916100760128872312200353757276412701109738360957368297792208895 rfl
  have hInt118 : (4186139431658662157775576889594574878472708233811362290052313501749591500769400187514711845207528489512471854348249381935902591040133824059355714743645323331913787985621 : Int) * 1099511627776 ≤ (2331304942182 : Int) * 1974305847905973674024969948133578648160398285601250991657997966746783473231359437742187548815786995145889855038233265509162724875432794597306138624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1705305188919598982262047834082234926667414154636843681127628742089602129350119242470409253663789927019902938937473136636850524521675518184605028885639042631702207791104 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogP6) / ((1 : Rat) - (q11EdgeS003G011082F00LogY ^ 2))))) + ((q11EdgeS003G011082F00LogUp - q11EdgeS003G011082F00LogDown) / q11EdgeS003G011082F00LogDown)) + ((q11EdgeS003G011082F00LogK : Rat) * L2.hi))) = N3.frac (2331304942182) 1099511627776 := root129_rup_cert (2331304942182 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G011082F00LogPositive.lo = N3.frac (582826235545) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G011082F00LogPositive.hi = N3.frac (1165652471091) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2331304942180 : Int) * 274877906944 = (582826235545 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogP6) / ((1 : Rat) - (q11EdgeS003G011082F00LogY ^ 2))))) + ((q11EdgeS003G011082F00LogK : Rat) * L2.lo))) = q11EdgeS003G011082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2331304942182 : Int) * 549755813888 = (1165652471091 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082F00LogY * q11EdgeS003G011082F00LogP6) / ((1 : Rat) - (q11EdgeS003G011082F00LogY ^ 2))))) + ((q11EdgeS003G011082F00LogUp - q11EdgeS003G011082F00LogDown) / q11EdgeS003G011082F00LogDown)) + ((q11EdgeS003G011082F00LogK : Rat) * L2.hi))) = q11EdgeS003G011082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G011082F00LogValue : QI := ⟨((582826235545 : Rat) / 274877906944), ((1165652471091 : Rat) / 549755813888)⟩
theorem q11EdgeS003G011082F00LogValue_exact : logI q11EdgeS003G011082F00LogArgument = q11EdgeS003G011082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G011082F00LogArgument q11EdgeS003G011082F00LogK q11EdgeS003G011082F00LogPositive q11EdgeS003G011082F00LogValue q11EdgeS003G011082F00LogK_exact q11EdgeS003G011082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F00LogArgument = N3.frac (3255535191124040191457577984945612829321) (390646269618942091866053022258025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390646269618942091866053022258025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390646269618942091866053022258024999999 rfl
  have hInt7 : (0 : Int) * 390646269618942091866053022258025000000 < (3255535191124040191457577984945612829321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3255535191124040191457577984945612829320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G011082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082F00LogPositive.lo = N3.frac (582826235545) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G011082F00LogPositive.hi = N3.frac (1165652471091) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G011082F00LogValue.lo = N3.frac (582826235545) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G011082F00LogValue.hi = N3.frac (1165652471091) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (582826235545 : Int) * 274877906944 = (582826235545 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G011082F00LogPositive.lo = q11EdgeS003G011082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1165652471091 : Int) * 549755813888 = (1165652471091 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G011082F00LogPositive.hi = q11EdgeS003G011082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G011082F00AtanMagnitude : Rat := ((56847311503598604861 : Rat) / 4890640646875000000)
def q11EdgeS003G011082F00AtanReduced : Rat := ((4890640646875000000 : Rat) / 56847311503598604861)
def q11EdgeS003G011082F00AtanRatio : Rat := ((4890640646875000000 : Rat) / 56847311503598604861)
def q11EdgeS003G011082F00AtanDown : Rat := ((94592270351 : Rat) / 1099511627776)
def q11EdgeS003G011082F00AtanUp : Rat := ((5912016897 : Rat) / 68719476736)
def q11EdgeS003G011082F00AtanIndex : Nat := 0
theorem q11EdgeS003G011082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G011082F00AtanArgument = q11EdgeS003G011082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G011082F00AtanArgument = N3.frac (56847311503598604861) (4890640646875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (0 : Int) * 4890640646875000000 ≤ (56847311503598604861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56847311503598604861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G011082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G011082F00AtanMagnitude = N3.frac (56847311503598604861) (4890640646875000000) := rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (56847311503598604861 : Int) * 4890640646875000000 = (56847311503598604861 : Int) * 4890640646875000000 := rfl
  have hBridge11 : q11EdgeS003G011082F00AtanArgument = q11EdgeS003G011082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G011082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G011082F00AtanMagnitude = q11EdgeS003G011082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G011082F00AtanMagnitude = N3.frac (56847311503598604861) (4890640646875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (1 : Int) * 4890640646875000000 < (56847311503598604861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51956670856723604860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G011082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56847311503598604861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (56847311503598604861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4890640646875000000 * (56847311503598604861 : Int) = (4890640646875000000 : Int) * 1 * (56847311503598604861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G011082F00AtanMagnitude) = N3.frac (4890640646875000000) (56847311503598604861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G011082F00AtanReduced = N3.frac (4890640646875000000) (56847311503598604861) := rfl
  have hInt14 : (56847311503598604861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (56847311503598604861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4890640646875000000 : Int) * 56847311503598604861 = (4890640646875000000 : Int) * 56847311503598604861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G011082F00AtanMagnitude) = q11EdgeS003G011082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G011082F00AtanIndex_exact : atIdx q11EdgeS003G011082F00AtanReduced = q11EdgeS003G011082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G011082F00AtanReduced = N3.frac (4890640646875000000) (56847311503598604861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (56847311503598604861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56847311503598604860 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4890640646875000000 : Int) * 8 < (1 : Int) * 56847311503598604861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17722186328598604860 rfl
  have hBridge13 : q11EdgeS003G011082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G011082F00AtanIndex]
theorem q11EdgeS003G011082F00AtanRatio_exact : (q11EdgeS003G011082F00AtanReduced - (q11EdgeS003G011082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G011082F00AtanReduced * ((q11EdgeS003G011082F00AtanIndex : Rat) / 4)) = q11EdgeS003G011082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G011082F00AtanReduced = N3.frac (4890640646875000000) (56847311503598604861) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G011082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G011082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G011082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G011082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (56847311503598604861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56847311503598604861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4890640646875000000 : Int) * 1 - (0 : Int) * 56847311503598604861) * (56847311503598604861 : Int) = (4890640646875000000 : Int) * 56847311503598604861 * 1 := rfl
  have hBridge16 : (q11EdgeS003G011082F00AtanReduced - ((q11EdgeS003G011082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (4890640646875000000) (56847311503598604861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (56847311503598604861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4890640646875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 56847311503598604861 * 1 := rfl
  have hBridge22 : (q11EdgeS003G011082F00AtanReduced * ((q11EdgeS003G011082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G011082F00AtanReduced * ((q11EdgeS003G011082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (56847311503598604861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56847311503598604861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4890640646875000000 : Int) * 1 * (56847311503598604861 : Int) = (4890640646875000000 : Int) * 56847311503598604861 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082F00AtanReduced - ((q11EdgeS003G011082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082F00AtanReduced * ((q11EdgeS003G011082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4890640646875000000) (56847311503598604861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G011082F00AtanRatio = N3.frac (4890640646875000000) (56847311503598604861) := rfl
  have hInt35 : (56847311503598604861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (56847311503598604861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4890640646875000000 : Int) * 56847311503598604861 = (4890640646875000000 : Int) * 56847311503598604861 := rfl
  have hBridge38 : ((q11EdgeS003G011082F00AtanReduced - ((q11EdgeS003G011082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082F00AtanReduced * ((q11EdgeS003G011082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G011082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G011082F00AtanDown_exact : rdn q11EdgeS003G011082F00AtanRatio = q11EdgeS003G011082F00AtanDown := by
  have hBridge1 : q11EdgeS003G011082F00AtanRatio = N3.frac (4890640646875000000) (56847311503598604861) := rfl
  have hInt2 : 0 < (56847311503598604861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (94592270351 : Int) * 56847311503598604861 ≤ (4890640646875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37089317201865223789 rfl
  have hInt4 : (4890640646875000000 : Int) * 1099511627776 < ((94592270351 : Int)+1) * 56847311503598604861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19757994301733381071 rfl
  have hBridge5 : (rdn q11EdgeS003G011082F00AtanRatio) = N3.frac (94592270351) 1099511627776 := root129_rdn_cert (94592270351 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082F00AtanDown = N3.frac (94592270351) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94592270351 : Int) * 1099511627776 = (94592270351 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G011082F00AtanRatio) = q11EdgeS003G011082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G011082F00AtanUp_exact : rup q11EdgeS003G011082F00AtanRatio = q11EdgeS003G011082F00AtanUp := by
  have hBridge1 : q11EdgeS003G011082F00AtanRatio = N3.frac (4890640646875000000) (56847311503598604861) := rfl
  have hInt2 : 0 < (56847311503598604861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((94592270352 : Int)-1) * 56847311503598604861 < (4890640646875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37089317201865223788 rfl
  have hInt4 : (4890640646875000000 : Int) * 1099511627776 ≤ (94592270352 : Int) * 56847311503598604861 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19757994301733381072 rfl
  have hBridge5 : (rup q11EdgeS003G011082F00AtanRatio) = N3.frac (94592270352) 1099511627776 := root129_rup_cert (94592270352 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082F00AtanUp = N3.frac (5912016897) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94592270352 : Int) * 68719476736 = (5912016897 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G011082F00AtanRatio) = q11EdgeS003G011082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G011082F00AtanH0 : Rat := ((8925518789495273136171312163243172433442981527377050972320376189137324048582837103113555574354811688858441025988816264946853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G011082F00AtanH1 : Rat := ((2456166830103717634657820102916210133051635761738647341053998064237483035867456734283192415752902587 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G011082F00AtanH2 : Rat := ((1217988901699448884869339293475210035079698142526722716645317626813580165093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G011082F00AtanH3 : Rat := ((143860789051827591831798478007609511109100945975935 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G011082F00AtanH4 : Rat := ((13217654737269510858799127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G011082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082F00AtanP1 : Rat := ((8947697610156673663201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G011082F00AtanP2 : Rat := ((80061292522803449223571611935960820381566401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G011082F00AtanP3 : Rat := ((716364235772342789097662514999219069260540371436794800619091709601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G011082F00AtanP4 : Rat := ((6409810560421903487114526732294909769460311808048863697833625239418825274410558372092801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G011082F00AtanP5 : Rat := ((57353046633044074924231071006239782763935766737760705920072381764328641530944505324762312432093228341390716001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G011082F00AtanP6 : Rat := ((513177718293692728135940079562339587736518382127183242320014120667944396247065211076105077213387228190809683278928294496688915579201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G011082F00AtanH6_exact : hsum (-q11EdgeS003G011082F00AtanDown ^ 2) 6 0 = q11EdgeS003G011082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G011082F00AtanDown = N3.frac (94592270351) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94592270351 : Int) * (94592270351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8947697610156673663201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F00AtanDown ^ 2) = (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) := pow_two q11EdgeS003G011082F00AtanDown
  have hBridge8 : (q11EdgeS003G011082F00AtanDown ^ 2) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F00AtanDown ^ 2)) = N3.frac (-8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G011082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G011082F00AtanH5_exact : hsum (-q11EdgeS003G011082F00AtanDown ^ 2) 5 1 = q11EdgeS003G011082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G011082F00AtanDown = N3.frac (94592270351) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94592270351 : Int) * (94592270351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8947697610156673663201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F00AtanDown ^ 2) = (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) := pow_two q11EdgeS003G011082F00AtanDown
  have hBridge8 : (q11EdgeS003G011082F00AtanDown ^ 2) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F00AtanDown ^ 2)) = N3.frac (-8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8947697610156673663201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F00AtanDown ^ 2)) * q11EdgeS003G011082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082F00AtanDown ^ 2)) * q11EdgeS003G011082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082F00AtanDown ^ 2)) * q11EdgeS003G011082F00AtanH6)) = q11EdgeS003G011082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F00AtanDown ^ 2) 5 0 q11EdgeS003G011082F00AtanH6 q11EdgeS003G011082F00AtanH5 q11EdgeS003G011082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5a314889151c8a1f : q11EdgeS003G011082F00AtanH4 = N3.frac (13217654737269510858799127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G011082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F00AtanH4_exact : hsum (-q11EdgeS003G011082F00AtanDown ^ 2) 4 2 = q11EdgeS003G011082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G011082F00AtanDown = N3.frac (94592270351) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94592270351 : Int) * (94592270351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8947697610156673663201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F00AtanDown ^ 2) = (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) := pow_two q11EdgeS003G011082F00AtanDown
  have hBridge8 : (q11EdgeS003G011082F00AtanDown ^ 2) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F00AtanDown ^ 2)) = N3.frac (-8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F00AtanH4 = N3.frac (13217654737269510858799127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a314889151c8a1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8947697610156673663201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8947697610156673663201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F00AtanDown ^ 2)) * q11EdgeS003G011082F00AtanH5) = N3.frac (-8947697610156673663201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8947697610156673663201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13217654737269510858799127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082F00AtanDown ^ 2)) * q11EdgeS003G011082F00AtanH5)) = N3.frac (13217654737269510858799127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13217654737269510858799127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13217654737269510858799127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082F00AtanDown ^ 2)) * q11EdgeS003G011082F00AtanH5)) = q11EdgeS003G011082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F00AtanDown ^ 2) 4 1 q11EdgeS003G011082F00AtanH5 q11EdgeS003G011082F00AtanH4 q11EdgeS003G011082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9137772755cabb9e : q11EdgeS003G011082F00AtanH3 = N3.frac (143860789051827591831798478007609511109100945975935) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G011082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F00AtanH3_exact : hsum (-q11EdgeS003G011082F00AtanDown ^ 2) 3 3 = q11EdgeS003G011082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G011082F00AtanDown = N3.frac (94592270351) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94592270351 : Int) * (94592270351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8947697610156673663201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F00AtanDown ^ 2) = (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) := pow_two q11EdgeS003G011082F00AtanDown
  have hBridge8 : (q11EdgeS003G011082F00AtanDown ^ 2) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F00AtanDown ^ 2)) = N3.frac (-8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F00AtanH3 = N3.frac (143860789051827591831798478007609511109100945975935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9137772755cabb9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F00AtanH4 = N3.frac (13217654737269510858799127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a314889151c8a1f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8947697610156673663201 : Int) * (13217654737269510858799127 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-118267577704542438623760061614643976690910825527 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F00AtanDown ^ 2)) * q11EdgeS003G011082F00AtanH4) = N3.frac (-118267577704542438623760061614643976690910825527) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-118267577704542438623760061614643976690910825527 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143860789051827591831798478007609511109100945975935 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082F00AtanDown ^ 2)) * q11EdgeS003G011082F00AtanH4)) = N3.frac (143860789051827591831798478007609511109100945975935) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143860789051827591831798478007609511109100945975935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143860789051827591831798478007609511109100945975935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082F00AtanDown ^ 2)) * q11EdgeS003G011082F00AtanH4)) = q11EdgeS003G011082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F00AtanDown ^ 2) 3 2 q11EdgeS003G011082F00AtanH4 q11EdgeS003G011082F00AtanH3 q11EdgeS003G011082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ce625699ecb6ba60 : q11EdgeS003G011082F00AtanH2 = N3.frac (1217988901699448884869339293475210035079698142526722716645317626813580165093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G011082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F00AtanH2_exact : hsum (-q11EdgeS003G011082F00AtanDown ^ 2) 2 4 = q11EdgeS003G011082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G011082F00AtanDown = N3.frac (94592270351) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94592270351 : Int) * (94592270351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8947697610156673663201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F00AtanDown ^ 2) = (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) := pow_two q11EdgeS003G011082F00AtanDown
  have hBridge8 : (q11EdgeS003G011082F00AtanDown ^ 2) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F00AtanDown ^ 2)) = N3.frac (-8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F00AtanH2 = N3.frac (1217988901699448884869339293475210035079698142526722716645317626813580165093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce625699ecb6ba60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F00AtanH3 = N3.frac (143860789051827591831798478007609511109100945975935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9137772755cabb9e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8947697610156673663201 : Int) * (143860789051827591831798478007609511109100945975935 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1287222838394291106377174907926499277749639601616244266591094136441067935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F00AtanDown ^ 2)) * q11EdgeS003G011082F00AtanH3) = N3.frac (-1287222838394291106377174907926499277749639601616244266591094136441067935) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1287222838394291106377174907926499277749639601616244266591094136441067935 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217988901699448884869339293475210035079698142526722716645317626813580165093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082F00AtanDown ^ 2)) * q11EdgeS003G011082F00AtanH3)) = N3.frac (1217988901699448884869339293475210035079698142526722716645317626813580165093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217988901699448884869339293475210035079698142526722716645317626813580165093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217988901699448884869339293475210035079698142526722716645317626813580165093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082F00AtanDown ^ 2)) * q11EdgeS003G011082F00AtanH3)) = q11EdgeS003G011082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F00AtanDown ^ 2) 2 3 q11EdgeS003G011082F00AtanH3 q11EdgeS003G011082F00AtanH2 q11EdgeS003G011082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5d3c3b6f8ae6d8cd : q11EdgeS003G011082F00AtanH1 = N3.frac (2456166830103717634657820102916210133051635761738647341053998064237483035867456734283192415752902587) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G011082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F00AtanH1_exact : hsum (-q11EdgeS003G011082F00AtanDown ^ 2) 1 5 = q11EdgeS003G011082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G011082F00AtanDown = N3.frac (94592270351) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94592270351 : Int) * (94592270351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8947697610156673663201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F00AtanDown ^ 2) = (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) := pow_two q11EdgeS003G011082F00AtanDown
  have hBridge8 : (q11EdgeS003G011082F00AtanDown ^ 2) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F00AtanDown ^ 2)) = N3.frac (-8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F00AtanH1 = N3.frac (2456166830103717634657820102916210133051635761738647341053998064237483035867456734283192415752902587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5d3c3b6f8ae6d8cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F00AtanH2 = N3.frac (1217988901699448884869339293475210035079698142526722716645317626813580165093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce625699ecb6ba60
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8947697610156673663201 : Int) * (1217988901699448884869339293475210035079698142526722716645317626813580165093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10898196384933510508429967709622559314487961583286608234834992797180747409183100993328794658842693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F00AtanDown ^ 2)) * q11EdgeS003G011082F00AtanH2) = N3.frac (-10898196384933510508429967709622559314487961583286608234834992797180747409183100993328794658842693) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10898196384933510508429967709622559314487961583286608234834992797180747409183100993328794658842693 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456166830103717634657820102916210133051635761738647341053998064237483035867456734283192415752902587 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082F00AtanDown ^ 2)) * q11EdgeS003G011082F00AtanH2)) = N3.frac (2456166830103717634657820102916210133051635761738647341053998064237483035867456734283192415752902587) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456166830103717634657820102916210133051635761738647341053998064237483035867456734283192415752902587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456166830103717634657820102916210133051635761738647341053998064237483035867456734283192415752902587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082F00AtanDown ^ 2)) * q11EdgeS003G011082F00AtanH2)) = q11EdgeS003G011082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F00AtanDown ^ 2) 1 4 q11EdgeS003G011082F00AtanH2 q11EdgeS003G011082F00AtanH1 q11EdgeS003G011082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f3c305cbac42a9a0 : q11EdgeS003G011082F00AtanH0 = N3.frac (8925518789495273136171312163243172433442981527377050972320376189137324048582837103113555574354811688858441025988816264946853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G011082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F00AtanH0_exact : hsum (-q11EdgeS003G011082F00AtanDown ^ 2) 0 6 = q11EdgeS003G011082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G011082F00AtanDown = N3.frac (94592270351) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94592270351 : Int) * (94592270351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8947697610156673663201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F00AtanDown ^ 2) = (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) := pow_two q11EdgeS003G011082F00AtanDown
  have hBridge8 : (q11EdgeS003G011082F00AtanDown ^ 2) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F00AtanDown ^ 2)) = N3.frac (-8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F00AtanH0 = N3.frac (8925518789495273136171312163243172433442981527377050972320376189137324048582837103113555574354811688858441025988816264946853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3c305cbac42a9a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F00AtanH1 = N3.frac (2456166830103717634657820102916210133051635761738647341053998064237483035867456734283192415752902587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5d3c3b6f8ae6d8cd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8947697610156673663201 : Int) * (2456166830103717634657820102916210133051635761738647341053998064237483035867456734283192415752902587 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-21977038075865126986447767747263711109449044776208499637858481276019961705517636278165574760865897066963464896753799600987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F00AtanDown ^ 2)) * q11EdgeS003G011082F00AtanH1) = N3.frac (-21977038075865126986447767747263711109449044776208499637858481276019961705517636278165574760865897066963464896753799600987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-21977038075865126986447767747263711109449044776208499637858481276019961705517636278165574760865897066963464896753799600987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8925518789495273136171312163243172433442981527377050972320376189137324048582837103113555574354811688858441025988816264946853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082F00AtanDown ^ 2)) * q11EdgeS003G011082F00AtanH1)) = N3.frac (8925518789495273136171312163243172433442981527377050972320376189137324048582837103113555574354811688858441025988816264946853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8925518789495273136171312163243172433442981527377050972320376189137324048582837103113555574354811688858441025988816264946853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8925518789495273136171312163243172433442981527377050972320376189137324048582837103113555574354811688858441025988816264946853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082F00AtanDown ^ 2)) * q11EdgeS003G011082F00AtanH1)) = q11EdgeS003G011082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F00AtanDown ^ 2) 0 5 q11EdgeS003G011082F00AtanH1 q11EdgeS003G011082F00AtanH0 q11EdgeS003G011082F00AtanH1_exact hBridge33
theorem q11EdgeS003G011082F00AtanP0_exact : (q11EdgeS003G011082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G011082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G011082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_82d04aa580726229 : q11EdgeS003G011082F00AtanP1 = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G011082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F00AtanP1_exact : (q11EdgeS003G011082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G011082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G011082F00AtanP1 = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_82d04aa580726229
  have hBridge2 : q11EdgeS003G011082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082F00AtanDown = N3.frac (94592270351) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94592270351 : Int) * (94592270351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8947697610156673663201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F00AtanDown ^ 2) = (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) := pow_two q11EdgeS003G011082F00AtanDown
  have hBridge10 : (q11EdgeS003G011082F00AtanDown ^ 2) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8947697610156673663201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8947697610156673663201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F00AtanP0 * (q11EdgeS003G011082F00AtanDown ^ 2)) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8947697610156673663201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8947697610156673663201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F00AtanP0 * (q11EdgeS003G011082F00AtanDown ^ 2)) = q11EdgeS003G011082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F00AtanDown ^ 2) 0 q11EdgeS003G011082F00AtanP0 q11EdgeS003G011082F00AtanP1 q11EdgeS003G011082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_19ee27ba744f557b : q11EdgeS003G011082F00AtanP2 = N3.frac (80061292522803449223571611935960820381566401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G011082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F00AtanP2_exact : (q11EdgeS003G011082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G011082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G011082F00AtanP2 = N3.frac (80061292522803449223571611935960820381566401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19ee27ba744f557b
  have hBridge2 : q11EdgeS003G011082F00AtanP1 = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_82d04aa580726229
  have hBridge3 : q11EdgeS003G011082F00AtanDown = N3.frac (94592270351) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94592270351 : Int) * (94592270351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8947697610156673663201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F00AtanDown ^ 2) = (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) := pow_two q11EdgeS003G011082F00AtanDown
  have hBridge10 : (q11EdgeS003G011082F00AtanDown ^ 2) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8947697610156673663201 : Int) * (8947697610156673663201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (80061292522803449223571611935960820381566401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F00AtanP1 * (q11EdgeS003G011082F00AtanDown ^ 2)) = N3.frac (80061292522803449223571611935960820381566401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80061292522803449223571611935960820381566401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (80061292522803449223571611935960820381566401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F00AtanP1 * (q11EdgeS003G011082F00AtanDown ^ 2)) = q11EdgeS003G011082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F00AtanDown ^ 2) 1 q11EdgeS003G011082F00AtanP1 q11EdgeS003G011082F00AtanP2 q11EdgeS003G011082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2f9ab2659f4e5508 : q11EdgeS003G011082F00AtanP3 = N3.frac (716364235772342789097662514999219069260540371436794800619091709601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G011082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F00AtanP3_exact : (q11EdgeS003G011082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G011082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G011082F00AtanP3 = N3.frac (716364235772342789097662514999219069260540371436794800619091709601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f9ab2659f4e5508
  have hBridge2 : q11EdgeS003G011082F00AtanP2 = N3.frac (80061292522803449223571611935960820381566401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19ee27ba744f557b
  have hBridge3 : q11EdgeS003G011082F00AtanDown = N3.frac (94592270351) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94592270351 : Int) * (94592270351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8947697610156673663201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F00AtanDown ^ 2) = (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) := pow_two q11EdgeS003G011082F00AtanDown
  have hBridge10 : (q11EdgeS003G011082F00AtanDown ^ 2) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80061292522803449223571611935960820381566401 : Int) * (8947697610156673663201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (716364235772342789097662514999219069260540371436794800619091709601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F00AtanP2 * (q11EdgeS003G011082F00AtanDown ^ 2)) = N3.frac (716364235772342789097662514999219069260540371436794800619091709601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (716364235772342789097662514999219069260540371436794800619091709601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (716364235772342789097662514999219069260540371436794800619091709601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F00AtanP2 * (q11EdgeS003G011082F00AtanDown ^ 2)) = q11EdgeS003G011082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F00AtanDown ^ 2) 2 q11EdgeS003G011082F00AtanP2 q11EdgeS003G011082F00AtanP3 q11EdgeS003G011082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d5e0926eb586d81e : q11EdgeS003G011082F00AtanP4 = N3.frac (6409810560421903487114526732294909769460311808048863697833625239418825274410558372092801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G011082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F00AtanP4_exact : (q11EdgeS003G011082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G011082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G011082F00AtanP4 = N3.frac (6409810560421903487114526732294909769460311808048863697833625239418825274410558372092801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5e0926eb586d81e
  have hBridge2 : q11EdgeS003G011082F00AtanP3 = N3.frac (716364235772342789097662514999219069260540371436794800619091709601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f9ab2659f4e5508
  have hBridge3 : q11EdgeS003G011082F00AtanDown = N3.frac (94592270351) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94592270351 : Int) * (94592270351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8947697610156673663201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F00AtanDown ^ 2) = (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) := pow_two q11EdgeS003G011082F00AtanDown
  have hBridge10 : (q11EdgeS003G011082F00AtanDown ^ 2) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (716364235772342789097662514999219069260540371436794800619091709601 : Int) * (8947697610156673663201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6409810560421903487114526732294909769460311808048863697833625239418825274410558372092801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F00AtanP3 * (q11EdgeS003G011082F00AtanDown ^ 2)) = N3.frac (6409810560421903487114526732294909769460311808048863697833625239418825274410558372092801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6409810560421903487114526732294909769460311808048863697833625239418825274410558372092801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6409810560421903487114526732294909769460311808048863697833625239418825274410558372092801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F00AtanP3 * (q11EdgeS003G011082F00AtanDown ^ 2)) = q11EdgeS003G011082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F00AtanDown ^ 2) 3 q11EdgeS003G011082F00AtanP3 q11EdgeS003G011082F00AtanP4 q11EdgeS003G011082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_60991231b3fb6088 : q11EdgeS003G011082F00AtanP5 = N3.frac (57353046633044074924231071006239782763935766737760705920072381764328641530944505324762312432093228341390716001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G011082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F00AtanP5_exact : (q11EdgeS003G011082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G011082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G011082F00AtanP5 = N3.frac (57353046633044074924231071006239782763935766737760705920072381764328641530944505324762312432093228341390716001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_60991231b3fb6088
  have hBridge2 : q11EdgeS003G011082F00AtanP4 = N3.frac (6409810560421903487114526732294909769460311808048863697833625239418825274410558372092801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5e0926eb586d81e
  have hBridge3 : q11EdgeS003G011082F00AtanDown = N3.frac (94592270351) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94592270351 : Int) * (94592270351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8947697610156673663201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F00AtanDown ^ 2) = (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) := pow_two q11EdgeS003G011082F00AtanDown
  have hBridge10 : (q11EdgeS003G011082F00AtanDown ^ 2) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6409810560421903487114526732294909769460311808048863697833625239418825274410558372092801 : Int) * (8947697610156673663201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (57353046633044074924231071006239782763935766737760705920072381764328641530944505324762312432093228341390716001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F00AtanP4 * (q11EdgeS003G011082F00AtanDown ^ 2)) = N3.frac (57353046633044074924231071006239782763935766737760705920072381764328641530944505324762312432093228341390716001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57353046633044074924231071006239782763935766737760705920072381764328641530944505324762312432093228341390716001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (57353046633044074924231071006239782763935766737760705920072381764328641530944505324762312432093228341390716001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F00AtanP4 * (q11EdgeS003G011082F00AtanDown ^ 2)) = q11EdgeS003G011082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F00AtanDown ^ 2) 4 q11EdgeS003G011082F00AtanP4 q11EdgeS003G011082F00AtanP5 q11EdgeS003G011082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_facecbeba8f49f3d : q11EdgeS003G011082F00AtanP6 = N3.frac (513177718293692728135940079562339587736518382127183242320014120667944396247065211076105077213387228190809683278928294496688915579201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G011082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F00AtanP6_exact : (q11EdgeS003G011082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G011082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G011082F00AtanP6 = N3.frac (513177718293692728135940079562339587736518382127183242320014120667944396247065211076105077213387228190809683278928294496688915579201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_facecbeba8f49f3d
  have hBridge2 : q11EdgeS003G011082F00AtanP5 = N3.frac (57353046633044074924231071006239782763935766737760705920072381764328641530944505324762312432093228341390716001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_60991231b3fb6088
  have hBridge3 : q11EdgeS003G011082F00AtanDown = N3.frac (94592270351) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94592270351 : Int) * (94592270351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8947697610156673663201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F00AtanDown ^ 2) = (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanDown) := pow_two q11EdgeS003G011082F00AtanDown
  have hBridge10 : (q11EdgeS003G011082F00AtanDown ^ 2) = N3.frac (8947697610156673663201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57353046633044074924231071006239782763935766737760705920072381764328641530944505324762312432093228341390716001 : Int) * (8947697610156673663201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (513177718293692728135940079562339587736518382127183242320014120667944396247065211076105077213387228190809683278928294496688915579201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F00AtanP5 * (q11EdgeS003G011082F00AtanDown ^ 2)) = N3.frac (513177718293692728135940079562339587736518382127183242320014120667944396247065211076105077213387228190809683278928294496688915579201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (513177718293692728135940079562339587736518382127183242320014120667944396247065211076105077213387228190809683278928294496688915579201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (513177718293692728135940079562339587736518382127183242320014120667944396247065211076105077213387228190809683278928294496688915579201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F00AtanP5 * (q11EdgeS003G011082F00AtanDown ^ 2)) = q11EdgeS003G011082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F00AtanDown ^ 2) 5 q11EdgeS003G011082F00AtanP5 q11EdgeS003G011082F00AtanP6 q11EdgeS003G011082F00AtanP5_exact hBridge19
def q11EdgeS003G011082F00AtanSeries : QI := ⟨((13268814520192250329159721685132781178084602765410018316725153491016466562676169394139914676523212353854700844406872956243548650309846971417445588942032576801849 : Rat) / (45045 * 2 ^ 520)), ((13268814520333205893141791493061003871387454437775429731494033670117922192957205557064943637266830056298117817756797306251260373488938224295520442435094284768199 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G011082F00AtanShifted : QI := ⟨((13268814520192250329159721685132781178084602765410018316725153491016466562676169394139914676523212353854700844406872956243548650309846971417445588942032576801849 : Rat) / (45045 * 2 ^ 520)), ((13268814520333205893141791493061003871387454437775429731494033670117922192957205557064943637266830056298117817756797306251260373488938224295520442435094284768199 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G011082F00AtanPositive : QI := ⟨((4379192043348097503572303085828111203238390254692829294054858374397520825533038552165837712571844877975975390953415885104975599762155574654397430527255766905475414885149905557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4379192043350786017609533230985537674563906974055125680934753288296729726188717686138435997149862804089353319131896269952236885621180850666890187435036982544927271360234843499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G011082F00AtanValue : QI := ⟨((1632748895463 : Rat) / 1099511627776), ((1632748895465 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e76f253fc9dad3af : q11EdgeS003G011082F00AtanSeries.lo = N3.frac (13268814520192250329159721685132781178084602765410018316725153491016466562676169394139914676523212353854700844406872956243548650309846971417445588942032576801849) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ba768920e07320a : q11EdgeS003G011082F00AtanSeries.hi = N3.frac (13268814520333205893141791493061003871387454437775429731494033670117922192957205557064943637266830056298117817756797306251260373488938224295520442435094284768199) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F00AtanSeries_exact : atser q11EdgeS003G011082F00AtanRatio = q11EdgeS003G011082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G011082F00AtanRatio q11EdgeS003G011082F00AtanDown q11EdgeS003G011082F00AtanUp q11EdgeS003G011082F00AtanH0 q11EdgeS003G011082F00AtanP6 q11EdgeS003G011082F00AtanSeries
    q11EdgeS003G011082F00AtanDown_exact q11EdgeS003G011082F00AtanUp_exact q11EdgeS003G011082F00AtanH0_exact q11EdgeS003G011082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F00AtanDown = N3.frac (94592270351) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G011082F00AtanUp = N3.frac (5912016897) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G011082F00AtanH0 = N3.frac (8925518789495273136171312163243172433442981527377050972320376189137324048582837103113555574354811688858441025988816264946853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3c305cbac42a9a0
  have hBridge7 : q11EdgeS003G011082F00AtanP6 = N3.frac (513177718293692728135940079562339587736518382127183242320014120667944396247065211076105077213387228190809683278928294496688915579201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_facecbeba8f49f3d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (94592270351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94592270351 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G011082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (94592270351 : Int) * (8925518789495273136171312163243172433442981527377050972320376189137324048582837103113555574354811688858441025988816264946853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (844285086358867135333304397195912811779149062381148913486836442268900865868241585676311112742233429670192548098723925236318763622655403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanH0) = N3.frac (844285086358867135333304397195912811779149062381148913486836442268900865868241585676311112742233429670192548098723925236318763622655403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (94592270351 : Int) * (513177718293692728135940079562339587736518382127183242320014120667944396247065211076105077213387228190809683278928294496688915579201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (48542645466946300957957588285497276041242630957655643723651520160359733029237862236437811099852454405475598174309069374574143376812796744569551 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanP6) = N3.frac (48542645466946300957957588285497276041242630957655643723651520160359733029237862236437811099852454405475598174309069374574143376812796744569551) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (48542645466946300957957588285497276041242630957655643723651520160359733029237862236437811099852454405475598174309069374574143376812796744569551 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (48542645466946300957957588285497276041242630957655643723651520160359733029237862236437811099852454405475598174309069374574143376812796744569551 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanP6) / (13 : Rat)) = N3.frac (48542645466946300957957588285497276041242630957655643723651520160359733029237862236437811099852454405475598174309069374574143376812796744569551) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((844285086358867135333304397195912811779149062381148913486836442268900865868241585676311112742233429670192548098723925236318763622655403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (48542645466946300957957588285497276041242630957655643723651520160359733029237862236437811099852454405475598174309069374574143376812796744569551 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13268814520192250329159721685132781178084602765410018316725153491016466562676169394139914676523212353854700844406872956243548650309846971417445588942032576801849 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanH0) - ((q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanP6) / (13 : Rat))) = N3.frac (13268814520192250329159721685132781178084602765410018316725153491016466562676169394139914676523212353854700844406872956243548650309846971417445588942032576801849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((844285086358867135333304397195912811779149062381148913486836442268900865868241585676311112742233429670192548098723925236318763622655403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (48542645466946300957957588285497276041242630957655643723651520160359733029237862236437811099852454405475598174309069374574143376812796744569551 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13268814520192586729692807622998419824171421261532984128157690044627471467710880687089807294908510867885622821915902902138896612160612770231046901623472443790279 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanH0) + ((q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanP6) / (13 : Rat))) = N3.frac (13268814520192586729692807622998419824171421261532984128157690044627471467710880687089807294908510867885622821915902902138896612160612770231046901623472443790279) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5912016897 : Int) * 1099511627776 - (94592270351 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G011082F00AtanUp - q11EdgeS003G011082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13268814520192586729692807622998419824171421261532984128157690044627471467710880687089807294908510867885622821915902902138896612160612770231046901623472443790279 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13268814520333205893141791493061003871387454437775429731494033670117922192957205557064943637266830056298117817756797306251260373488938224295520442435094284768199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanH0) + ((q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G011082F00AtanUp - q11EdgeS003G011082F00AtanDown)) = N3.frac (13268814520333205893141791493061003871387454437775429731494033670117922192957205557064943637266830056298117817756797306251260373488938224295520442435094284768199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G011082F00AtanSeries.lo = N3.frac (13268814520192250329159721685132781178084602765410018316725153491016466562676169394139914676523212353854700844406872956243548650309846971417445588942032576801849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e76f253fc9dad3af
  have hBridge52 : q11EdgeS003G011082F00AtanSeries.hi = N3.frac (13268814520333205893141791493061003871387454437775429731494033670117922192957205557064943637266830056298117817756797306251260373488938224295520442435094284768199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ba768920e07320a
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13268814520192250329159721685132781178084602765410018316725153491016466562676169394139914676523212353854700844406872956243548650309846971417445588942032576801849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13268814520192250329159721685132781178084602765410018316725153491016466562676169394139914676523212353854700844406872956243548650309846971417445588942032576801849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanH0) - ((q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanP6) / (13 : Rat))) = q11EdgeS003G011082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13268814520333205893141791493061003871387454437775429731494033670117922192957205557064943637266830056298117817756797306251260373488938224295520442435094284768199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13268814520333205893141791493061003871387454437775429731494033670117922192957205557064943637266830056298117817756797306251260373488938224295520442435094284768199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanH0) + ((q11EdgeS003G011082F00AtanDown * q11EdgeS003G011082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G011082F00AtanUp - q11EdgeS003G011082F00AtanDown)) = q11EdgeS003G011082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_48384223f20a43ca : q11EdgeS003G011082F00AtanShifted.lo = N3.frac (13268814520192250329159721685132781178084602765410018316725153491016466562676169394139914676523212353854700844406872956243548650309846971417445588942032576801849) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f588ac26553b832 : q11EdgeS003G011082F00AtanShifted.hi = N3.frac (13268814520333205893141791493061003871387454437775429731494033670117922192957205557064943637266830056298117817756797306251260373488938224295520442435094284768199) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F00AtanShifted_exact : atanS q11EdgeS003G011082F00AtanReduced = q11EdgeS003G011082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G011082F00AtanReduced q11EdgeS003G011082F00AtanRatio q11EdgeS003G011082F00AtanIndex q11EdgeS003G011082F00AtanSeries q11EdgeS003G011082F00AtanShifted
    q11EdgeS003G011082F00AtanIndex_exact q11EdgeS003G011082F00AtanRatio_exact q11EdgeS003G011082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F00AtanSeries.lo = N3.frac (13268814520192250329159721685132781178084602765410018316725153491016466562676169394139914676523212353854700844406872956243548650309846971417445588942032576801849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e76f253fc9dad3af
  have hBridge5 : q11EdgeS003G011082F00AtanSeries.hi = N3.frac (13268814520333205893141791493061003871387454437775429731494033670117922192957205557064943637266830056298117817756797306251260373488938224295520442435094284768199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ba768920e07320a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13268814520192250329159721685132781178084602765410018316725153491016466562676169394139914676523212353854700844406872956243548650309846971417445588942032576801849 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13268814520192250329159721685132781178084602765410018316725153491016466562676169394139914676523212353854700844406872956243548650309846971417445588942032576801849 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G011082F00AtanSeries.lo) = N3.frac (13268814520192250329159721685132781178084602765410018316725153491016466562676169394139914676523212353854700844406872956243548650309846971417445588942032576801849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13268814520333205893141791493061003871387454437775429731494033670117922192957205557064943637266830056298117817756797306251260373488938224295520442435094284768199 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13268814520333205893141791493061003871387454437775429731494033670117922192957205557064943637266830056298117817756797306251260373488938224295520442435094284768199 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G011082F00AtanSeries.hi) = N3.frac (13268814520333205893141791493061003871387454437775429731494033670117922192957205557064943637266830056298117817756797306251260373488938224295520442435094284768199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G011082F00AtanShifted.lo = N3.frac (13268814520192250329159721685132781178084602765410018316725153491016466562676169394139914676523212353854700844406872956243548650309846971417445588942032576801849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48384223f20a43ca
  have hBridge17 : q11EdgeS003G011082F00AtanShifted.hi = N3.frac (13268814520333205893141791493061003871387454437775429731494033670117922192957205557064943637266830056298117817756797306251260373488938224295520442435094284768199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f588ac26553b832
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (13268814520192250329159721685132781178084602765410018316725153491016466562676169394139914676523212353854700844406872956243548650309846971417445588942032576801849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13268814520192250329159721685132781178084602765410018316725153491016466562676169394139914676523212353854700844406872956243548650309846971417445588942032576801849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G011082F00AtanSeries.lo) = q11EdgeS003G011082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (13268814520333205893141791493061003871387454437775429731494033670117922192957205557064943637266830056298117817756797306251260373488938224295520442435094284768199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13268814520333205893141791493061003871387454437775429731494033670117922192957205557064943637266830056298117817756797306251260373488938224295520442435094284768199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G011082F00AtanSeries.hi) = q11EdgeS003G011082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G011082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8ddfa94167af5d8a : q11EdgeS003G011082F00AtanPositive.lo = N3.frac (4379192043348097503572303085828111203238390254692829294054858374397520825533038552165837712571844877975975390953415885104975599762155574654397430527255766905475414885149905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_17dfe916c04c43c8 : q11EdgeS003G011082F00AtanPositive.hi = N3.frac (4379192043350786017609533230985537674563906974055125680934753288296729726188717686138435997149862804089353319131896269952236885621180850666890187435036982544927271360234843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F00AtanPositive_exact : atanP q11EdgeS003G011082F00AtanMagnitude = q11EdgeS003G011082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G011082F00AtanMagnitude q11EdgeS003G011082F00AtanReduced q11EdgeS003G011082F00AtanShifted q11EdgeS003G011082F00AtanPositive
    q11EdgeS003G011082F00AtanReduced_exact q11EdgeS003G011082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F00AtanMagnitude = N3.frac (56847311503598604861) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (1 : Int) * 4890640646875000000 < (56847311503598604861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51956670856723604860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G011082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G011082F00AtanShifted.lo = N3.frac (13268814520192250329159721685132781178084602765410018316725153491016466562676169394139914676523212353854700844406872956243548650309846971417445588942032576801849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48384223f20a43ca
  have hBridge24 : q11EdgeS003G011082F00AtanShifted.hi = N3.frac (13268814520333205893141791493061003871387454437775429731494033670117922192957205557064943637266830056298117817756797306251260373488938224295520442435094284768199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f588ac26553b832
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13268814520333205893141791493061003871387454437775429731494033670117922192957205557064943637266830056298117817756797306251260373488938224295520442435094284768199 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4379192043348097503572303085828111203238390254692829294054858374397520825533038552165837712571844877975975390953415885104975599762155574654397430527255766905475414885149905557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082F00AtanShifted.hi) = N3.frac (4379192043348097503572303085828111203238390254692829294054858374397520825533038552165837712571844877975975390953415885104975599762155574654397430527255766905475414885149905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13268814520192250329159721685132781178084602765410018316725153491016466562676169394139914676523212353854700844406872956243548650309846971417445588942032576801849 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4379192043350786017609533230985537674563906974055125680934753288296729726188717686138435997149862804089353319131896269952236885621180850666890187435036982544927271360234843499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082F00AtanShifted.lo) = N3.frac (4379192043350786017609533230985537674563906974055125680934753288296729726188717686138435997149862804089353319131896269952236885621180850666890187435036982544927271360234843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G011082F00AtanPositive.lo = N3.frac (4379192043348097503572303085828111203238390254692829294054858374397520825533038552165837712571844877975975390953415885104975599762155574654397430527255766905475414885149905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ddfa94167af5d8a
  have hBridge46 : q11EdgeS003G011082F00AtanPositive.hi = N3.frac (4379192043350786017609533230985537674563906974055125680934753288296729726188717686138435997149862804089353319131896269952236885621180850666890187435036982544927271360234843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17dfe916c04c43c8
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4379192043348097503572303085828111203238390254692829294054858374397520825533038552165837712571844877975975390953415885104975599762155574654397430527255766905475414885149905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4379192043348097503572303085828111203238390254692829294054858374397520825533038552165837712571844877975975390953415885104975599762155574654397430527255766905475414885149905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082F00AtanShifted.hi) = q11EdgeS003G011082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4379192043350786017609533230985537674563906974055125680934753288296729726188717686138435997149862804089353319131896269952236885621180850666890187435036982544927271360234843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4379192043350786017609533230985537674563906974055125680934753288296729726188717686138435997149862804089353319131896269952236885621180850666890187435036982544927271360234843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082F00AtanShifted.lo) = q11EdgeS003G011082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G011082F00AtanValue_exact : atanI q11EdgeS003G011082F00AtanArgument = q11EdgeS003G011082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G011082F00AtanArgument q11EdgeS003G011082F00AtanMagnitude q11EdgeS003G011082F00AtanPositive q11EdgeS003G011082F00AtanValue
    q11EdgeS003G011082F00AtanMagnitude_exact q11EdgeS003G011082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F00AtanArgument = N3.frac (56847311503598604861) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (0 : Int) * 4890640646875000000 ≤ (56847311503598604861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56847311503598604861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G011082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082F00AtanPositive.lo = N3.frac (4379192043348097503572303085828111203238390254692829294054858374397520825533038552165837712571844877975975390953415885104975599762155574654397430527255766905475414885149905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ddfa94167af5d8a
  have hBridge10 : q11EdgeS003G011082F00AtanPositive.hi = N3.frac (4379192043350786017609533230985537674563906974055125680934753288296729726188717686138435997149862804089353319131896269952236885621180850666890187435036982544927271360234843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17dfe916c04c43c8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1632748895463 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4379192043348097503572303085828111203238390254692829294054858374397520825533038552165837712571844877975975390953415885104975599762155574654397430527255766905475414885149905557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 613605722645557426152391272106419866068085114698579357697726076380593739096062745629380600223789256308519203770590154519676320245530656125755185049463568320112748749737951232 rfl
  have hInt13 : (4379192043348097503572303085828111203238390254692829294054858374397520825533038552165837712571844877975975390953415885104975599762155574654397430527255766905475414885149905557 : Int) * 1099511627776 < ((1632748895463 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2335391876008076784542491325765564210163887704581617711147771117137213198084908560864957425952617798868714609959928713452527506176657494475988485455805270079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G011082F00AtanPositive.lo) = N3.frac (1632748895463) 1099511627776 := root129_rdn_cert (1632748895463 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1632748895465 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4379192043350786017609533230985537674563906974055125680934753288296729726188717686138435997149862804089353319131896269952236885621180850666890187435036982544927271360234843499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 620660569365465583836251936385112260177989315095088877994774441456025094884612695656809782675245142522671987539252836991204183046940164608404242753974167225878453218101428223 rfl
  have hInt17 : (4379192043350786017609533230985537674563906974055125680934753288296729726188717686138435997149862804089353319131896269952236885621180850666890187435036982544927271360234843499 : Int) * 1099511627776 ≤ (1632748895465 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2328337029288168626858630661486871816053983504185108190850722752061781842296358610837528243501161912654561826191266030980999643375247985993339427751294671174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G011082F00AtanPositive.hi) = N3.frac (1632748895465) 1099511627776 := root129_rup_cert (1632748895465 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G011082F00AtanValue.lo = N3.frac (1632748895463) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G011082F00AtanValue.hi = N3.frac (1632748895465) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1632748895463 : Int) * 1099511627776 = (1632748895463 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G011082F00AtanPositive.lo) = q11EdgeS003G011082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1632748895465 : Int) * 1099511627776 = (1632748895465 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G011082F00AtanPositive.hi) = q11EdgeS003G011082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G011082F00 : EV := ⟨⟨((594244971521 : Rat) / 1099511627776), ((297122485763 : Rat) / 549755813888)⟩, ⟨((582826235545 : Rat) / 549755813888), ((1165652471091 : Rat) / 1099511627776)⟩, ⟨((1632748895463 : Rat) / 1099511627776), ((1632748895465 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G011082F00AtU_exact : edge q11EdgeS003G011082F00U q11EdgeS003G011082Y = q11EdgeS003G011082F00 := by
  refine q11Edge082_exact q11EdgeS003G011082F00U q11EdgeS003G011082Y q11EdgeS003G011082F00LogArgument q11EdgeS003G011082F00AtanArgument q11EdgeS003G011082F00LogValue q11EdgeS003G011082F00AtanValue q11EdgeS003G011082F00
    q11EdgeS003G011082F00LogArgument_exact q11EdgeS003G011082F00AtanArgument_exact q11EdgeS003G011082F00LogValue_exact q11EdgeS003G011082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F00U = N3.frac (56847311503598604861) (19764773452254445000) := rfl
  have hBridge5 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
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
  have hInt17 : 0 < (19764773452254445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19764773452254444999 rfl
  have hInt18 : (0 : Int) * 19764773452254445000 ≤ (56847311503598604861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56847311503598604861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G011082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3952954690450889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3952954690450888 rfl
  have hInt22 : (0 : Int) * 3952954690450889 ≤ (978128129375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 978128129375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G011082F00LogValue.lo = N3.frac (582826235545) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G011082F00LogValue.hi = N3.frac (1165652471091) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (582826235545 : Int) * (549755813888 : Int) = (582826235545 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F00LogValue.lo) = N3.frac (582826235545) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1165652471091 : Int) * (1099511627776 : Int) = (1165652471091 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F00LogValue.hi) = N3.frac (1165652471091) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G011082F00AtanValue.lo = N3.frac (1632748895463) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G011082F00AtanValue.hi = N3.frac (1632748895465) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((582826235545 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (33070421657 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F00LogValue.lo) - (1 : Rat)) = N3.frac (33070421657) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10865799115556077919440732160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (56847311503598604861 : Int) * (33070421657 : Int) * (10865799115556077919440732160000 : Int) = (1879964561490832535630199874677 : Int) * 19764773452254445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F00LogValue.lo) - (1 : Rat))) = N3.frac (1879964561490832535630199874677) (10865799115556077919440732160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (978128129375000 : Int) * (1632748895463 : Int) * (543289955777803895972036608 : Int) = (199629702857290201815703125 : Int) * 3952954690450889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G011082Y * q11EdgeS003G011082F00AtanValue.lo) = N3.frac (199629702857290201815703125) (543289955777803895972036608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10865799115556077919440732160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10865799115556077919440732160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1879964561490832535630199874677 : Int) * 543289955777803895972036608 + (199629702857290201815703125 : Int) * 10865799115556077919440732160000) * (10865799115556077919440732160000 : Int) = (5872558618636636571944262374677 : Int) * 10865799115556077919440732160000 * 543289955777803895972036608 := rfl
  have hBridge57 : ((q11EdgeS003G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F00AtanValue.lo)) = N3.frac (5872558618636636571944262374677) (10865799115556077919440732160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1165652471091 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (66140843315 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F00LogValue.hi) - (1 : Rat)) = N3.frac (66140843315) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (149873091249049350612975616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (56847311503598604861 : Int) * (66140843315 : Int) * (149873091249049350612975616000 : Int) = (25930545676127671605268954167 : Int) * 19764773452254445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F00LogValue.hi) - (1 : Rat))) = N3.frac (25930545676127671605268954167) (149873091249049350612975616000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (978128129375000 : Int) * (1632748895465 : Int) * (543289955777803895972036608 : Int) = (199629702857534733848046875 : Int) * 3952954690450889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G011082Y * q11EdgeS003G011082F00AtanValue.hi) = N3.frac (199629702857534733848046875) (543289955777803895972036608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (149873091249049350612975616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4346319646222431167776292864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((25930545676127671605268954167 : Int) * 543289955777803895972036608 + (199629702857534733848046875 : Int) * 149873091249049350612975616000) * (4346319646222431167776292864000 : Int) = (2349023447467980347337174670843 : Int) * 149873091249049350612975616000 * 543289955777803895972036608 := rfl
  have hBridge77 : ((q11EdgeS003G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F00AtanValue.hi)) = N3.frac (2349023447467980347337174670843) (4346319646222431167776292864000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10865799115556077919440732160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (594244971521 : Int) * 10865799115556077919440732160000 ≤ (5872558618636636571944262374677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10617775771653642058150656868352 rfl
  have hInt80 : (5872558618636636571944262374677 : Int) * 1099511627776 < ((594244971521 : Int)+1) * 10865799115556077919440732160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248023343902435861290075291647 rfl
  have hBridge81 : (rdn ((q11EdgeS003G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F00AtanValue.lo))) = N3.frac (594244971521) 1099511627776 := root129_rdn_cert (594244971521 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4346319646222431167776292864000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((594244971526 : Int)-1) * 4346319646222431167776292864000 < (2349023447467980347337174670843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1513614228379138917683238535167 rfl
  have hInt84 : (2349023447467980347337174670843 : Int) * 1099511627776 ≤ (594244971526 : Int) * 4346319646222431167776292864000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2832705417843292250093054328832 rfl
  have hBridge85 : (rup ((q11EdgeS003G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F00AtanValue.hi))) = N3.frac (594244971526) 1099511627776 := root129_rup_cert (594244971526 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G011082F00.g.lo = N3.frac (594244971521) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (594244971521 : Int) * 1099511627776 = (594244971521 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F00AtanValue.lo))) = q11EdgeS003G011082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G011082F00.g.hi = N3.frac (297122485763) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (594244971526 : Int) * 549755813888 = (297122485763 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F00AtanValue.hi))) = q11EdgeS003G011082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G011082F00.l.lo = N3.frac (582826235545) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (582826235545 : Int) * 549755813888 = (582826235545 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F00LogValue.lo) = q11EdgeS003G011082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G011082F00.l.hi = N3.frac (1165652471091) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1165652471091 : Int) * 1099511627776 = (1165652471091 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F00LogValue.hi) = q11EdgeS003G011082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G011082F00.a.lo = N3.frac (1632748895463) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1632748895463 : Int) * 1099511627776 = (1632748895463 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G011082F00AtanValue.lo = q11EdgeS003G011082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G011082F00.a.hi = N3.frac (1632748895465) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1632748895465 : Int) * 1099511627776 = (1632748895465 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G011082F00AtanValue.hi = q11EdgeS003G011082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G011082F00_exact : edge (q11EdgeS003G011082X + frequencyEdge 0) q11EdgeS003G011082Y = q11EdgeS003G011082F00 := by
  rw [q11EdgeS003G011082F00U_exact]
  exact q11EdgeS003G011082F00AtU_exact

end Li2Lean.P0.Q11Data
end
