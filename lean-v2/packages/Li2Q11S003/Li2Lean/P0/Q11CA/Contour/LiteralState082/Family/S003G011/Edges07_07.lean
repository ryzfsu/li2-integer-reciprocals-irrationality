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
def q11EdgeS003G011082P07U : Rat := ((3091194330460641467 : Rat) / 2470596681531805625)
def q11EdgeS003G011082P07LogArgument : Rat := ((9929206856435543457857280171744912089 : Rat) / 6103847962795970185407078472781640625)
def q11EdgeS003G011082P07AtanArgument : Rat := ((3091194330460641467 : Rat) / 611330080859375000)
theorem q11EdgeS003G011082P07U_exact : q11EdgeS003G011082X - pinnedEdge 7 = q11EdgeS003G011082P07U := by
  have hBridge1 : q11EdgeS003G011082X = N3.frac (46964924777471382361) (19764773452254445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2470596681531805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46964924777471382361 : Int) * 32 - (36 : Int) * 19764773452254445000) * (2470596681531805625 : Int) = (3091194330460641467 : Int) * 19764773452254445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G011082X - pinnedEdge 7) = N3.frac (3091194330460641467) (2470596681531805625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G011082P07U = N3.frac (3091194330460641467) (2470596681531805625) := rfl
  have hInt9 : (2470596681531805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2470596681531805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3091194330460641467 : Int) * 2470596681531805625 = (3091194330460641467 : Int) * 2470596681531805625 := rfl
  have hBridge12 : (q11EdgeS003G011082X - pinnedEdge 7) = q11EdgeS003G011082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G011082P07LogArgument_exact : q11EdgeS003G011082P07U ^ 2 + q11EdgeS003G011082Y ^ 2 = q11EdgeS003G011082P07LogArgument := by
  have hBridge1 : q11EdgeS003G011082P07U = N3.frac (3091194330460641467) (2470596681531805625) := rfl
  have hInt2 : (2470596681531805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2470596681531805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6103847962795970185407078472781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3091194330460641467 : Int) * (3091194330460641467 : Int) * (6103847962795970185407078472781640625 : Int) = (9555482388672013482118754781119912089 : Int) * 2470596681531805625 * 2470596681531805625 := rfl
  have hBridge6 : (q11EdgeS003G011082P07U * q11EdgeS003G011082P07U) = N3.frac (9555482388672013482118754781119912089) (6103847962795970185407078472781640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P07U ^ 2) = (q11EdgeS003G011082P07U * q11EdgeS003G011082P07U) := pow_two q11EdgeS003G011082P07U
  have hBridge8 : (q11EdgeS003G011082P07U ^ 2) = N3.frac (9555482388672013482118754781119912089) (6103847962795970185407078472781640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt10 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (978128129375000 : Int) * (978128129375000 : Int) * (15625850784757683674642120890321 : Int) = (956734637474636737890625000000 : Int) * 3952954690450889 * 3952954690450889 := rfl
  have hBridge14 : (q11EdgeS003G011082Y * q11EdgeS003G011082Y) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G011082Y ^ 2) = (q11EdgeS003G011082Y * q11EdgeS003G011082Y) := pow_two q11EdgeS003G011082Y
  have hBridge16 : (q11EdgeS003G011082Y ^ 2) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := hBridge15.trans hBridge14
  have hInt17 : (6103847962795970185407078472781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6103847962795970185407078472781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9555482388672013482118754781119912089 : Int) * 15625850784757683674642120890321 + (956734637474636737890625000000 : Int) * 6103847962795970185407078472781640625) * (6103847962795970185407078472781640625 : Int) = (9929206856435543457857280171744912089 : Int) * 6103847962795970185407078472781640625 * 15625850784757683674642120890321 := rfl
  have hBridge21 : ((q11EdgeS003G011082P07U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = N3.frac (9929206856435543457857280171744912089) (6103847962795970185407078472781640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G011082P07LogArgument = N3.frac (9929206856435543457857280171744912089) (6103847962795970185407078472781640625) := rfl
  have hInt23 : (6103847962795970185407078472781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6103847962795970185407078472781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9929206856435543457857280171744912089 : Int) * 6103847962795970185407078472781640625 = (9929206856435543457857280171744912089 : Int) * 6103847962795970185407078472781640625 := rfl
  have hBridge26 : ((q11EdgeS003G011082P07U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = q11EdgeS003G011082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G011082P07AtanArgument_exact : q11EdgeS003G011082P07U / q11EdgeS003G011082Y = q11EdgeS003G011082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G011082P07U = N3.frac (3091194330460641467) (2470596681531805625) := rfl
  have hBridge2 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt3 : (2470596681531805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (611330080859375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (978128129375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3091194330460641467 : Int) * 3952954690450889 * (611330080859375000 : Int) = (3091194330460641467 : Int) * 2470596681531805625 * (978128129375000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G011082P07U / q11EdgeS003G011082Y) = N3.frac (3091194330460641467) (611330080859375000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G011082P07AtanArgument = N3.frac (3091194330460641467) (611330080859375000) := rfl
  have hInt10 : (611330080859375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (611330080859375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3091194330460641467 : Int) * 611330080859375000 = (3091194330460641467 : Int) * 611330080859375000 := rfl
  have hBridge13 : (q11EdgeS003G011082P07U / q11EdgeS003G011082Y) = q11EdgeS003G011082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G011082P07LogK : Int := 1
def q11EdgeS003G011082P07LogDown : Rat := ((13973355491 : Rat) / 17179869184)
def q11EdgeS003G011082P07LogUp : Rat := ((894294751425 : Rat) / 1099511627776)
def q11EdgeS003G011082P07LogY : Rat := ((-3206513693 : Rat) / 31153224675)
theorem q11EdgeS003G011082P07LogK_exact : logRed q11EdgeS003G011082P07LogArgument = q11EdgeS003G011082P07LogK := by
  have hBridge1 : q11EdgeS003G011082P07LogArgument = N3.frac (9929206856435543457857280171744912089) (6103847962795970185407078472781640625) := rfl
  have hInt2 : (6103847962795970185407078472781640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2071050107771496798801417468500846434 : Int) * 9929206856435543457857280171744912089 + (-3369003463953693234132896078309216353 : Int) * 6103847962795970185407078472781640625 = 1 := rfl
  have hBridge4 : q11EdgeS003G011082P07LogArgument.num = (9929206856435543457857280171744912089 : Int) ∧ q11EdgeS003G011082P07LogArgument.den = (6103847962795970185407078472781640625 : Nat) := N3.canonical hInt2 (2071050107771496798801417468500846434) (-3369003463953693234132896078309216353) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 122 ≤ 9929206856435543457857280171744912089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9929206856435543457857280171744912089 : Nat) < 2 ^ (122 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9929206856435543457857280171744912089 = 122 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 122 ≤ 6103847962795970185407078472781640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6103847962795970185407078472781640625 : Nat) < 2 ^ (122 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6103847962795970185407078472781640625 = 122 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (6103847962795970185407078472781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6103847962795970185407078472781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9929206856435543457857280171744912089 : Int) * 1 * (6103847962795970185407078472781640625 : Int) = (9929206856435543457857280171744912089 : Int) * 6103847962795970185407078472781640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G011082P07LogArgument / pow2z (0 : Int)) = N3.frac (9929206856435543457857280171744912089) (6103847962795970185407078472781640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6103847962795970185407078472781640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6103847962795970185407078472781640624 rfl
  have hInt41 : (4 : Int) * 6103847962795970185407078472781640625 < (9929206856435543457857280171744912089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5372228718122749631943526624108173766 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G011082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (122 : Int) - 122 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G011082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G011082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9929206856435543457857280171744912089 : Int) - (Nat.log2 6103847962795970185407078472781640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G011082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G011082P07LogDown_exact : rdn (q11EdgeS003G011082P07LogArgument / pow2z q11EdgeS003G011082P07LogK) = q11EdgeS003G011082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G011082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G011082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P07LogArgument = N3.frac (9929206856435543457857280171744912089) (6103847962795970185407078472781640625) := rfl
  have hInt10 : (6103847962795970185407078472781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12207695925591940370814156945563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9929206856435543457857280171744912089 : Int) * 1 * (12207695925591940370814156945563281250 : Int) = (9929206856435543457857280171744912089 : Int) * 6103847962795970185407078472781640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P07LogArgument / pow2z q11EdgeS003G011082P07LogK) = N3.frac (9929206856435543457857280171744912089) (12207695925591940370814156945563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12207695925591940370814156945563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (894294751424 : Int) * 12207695925591940370814156945563281250 ≤ (9929206856435543457857280171744912089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7042414596768908594699428091860584064 rfl
  have hInt18 : (9929206856435543457857280171744912089 : Int) * 1099511627776 < ((894294751424 : Int)+1) * 12207695925591940370814156945563281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5165281328823031776114728853702697185 rfl
  have hBridge19 : (rdn (q11EdgeS003G011082P07LogArgument / pow2z q11EdgeS003G011082P07LogK)) = N3.frac (894294751424) 1099511627776 := root129_rdn_cert (894294751424 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082P07LogDown = N3.frac (13973355491) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (894294751424 : Int) * 17179869184 = (13973355491 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G011082P07LogArgument / pow2z q11EdgeS003G011082P07LogK)) = q11EdgeS003G011082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082P07LogUp_exact : rup (q11EdgeS003G011082P07LogArgument / pow2z q11EdgeS003G011082P07LogK) = q11EdgeS003G011082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G011082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G011082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P07LogArgument = N3.frac (9929206856435543457857280171744912089) (6103847962795970185407078472781640625) := rfl
  have hInt10 : (6103847962795970185407078472781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12207695925591940370814156945563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9929206856435543457857280171744912089 : Int) * 1 * (12207695925591940370814156945563281250 : Int) = (9929206856435543457857280171744912089 : Int) * 6103847962795970185407078472781640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P07LogArgument / pow2z q11EdgeS003G011082P07LogK) = N3.frac (9929206856435543457857280171744912089) (12207695925591940370814156945563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12207695925591940370814156945563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((894294751425 : Int)-1) * 12207695925591940370814156945563281250 < (9929206856435543457857280171744912089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7042414596768908594699428091860584063 rfl
  have hInt18 : (9929206856435543457857280171744912089 : Int) * 1099511627776 ≤ (894294751425 : Int) * 12207695925591940370814156945563281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5165281328823031776114728853702697186 rfl
  have hBridge19 : (rup (q11EdgeS003G011082P07LogArgument / pow2z q11EdgeS003G011082P07LogK)) = N3.frac (894294751425) 1099511627776 := root129_rup_cert (894294751425 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082P07LogUp = N3.frac (894294751425) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (894294751425 : Int) * 1099511627776 = (894294751425 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G011082P07LogArgument / pow2z q11EdgeS003G011082P07LogK)) = q11EdgeS003G011082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082P07LogY_exact : logCoordinate q11EdgeS003G011082P07LogDown = q11EdgeS003G011082P07LogY := by
  have hBridge1 : q11EdgeS003G011082P07LogDown = N3.frac (13973355491) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((13973355491 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-3206513693 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS003G011082P07LogDown - (1 : Rat)) = N3.frac (-3206513693) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((13973355491 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (31153224675 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS003G011082P07LogDown + (1 : Rat)) = N3.frac (31153224675) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-3206513693 : Int) * 17179869184 * (31153224675 : Int) = (-3206513693 : Int) * 17179869184 * (31153224675 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G011082P07LogDown - (1 : Rat)) / (q11EdgeS003G011082P07LogDown + (1 : Rat))) = N3.frac (-3206513693) (31153224675) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G011082P07LogDown = ((q11EdgeS003G011082P07LogDown - (1 : Rat)) / (q11EdgeS003G011082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G011082P07LogDown = N3.frac (-3206513693) (31153224675) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G011082P07LogY = N3.frac (-3206513693) (31153224675) := rfl
  have hInt23 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-3206513693 : Int) * 31153224675 = (-3206513693 : Int) * 31153224675 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G011082P07LogDown = q11EdgeS003G011082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G011082P07LogH0 : Rat := ((22178913569140400717092046072894618154640148700548794981220752601942004867068969356163382215555537880303956 : Rat) / 22100369894649470847678094149641695655363045964470074443208447073451401663054673456401468352413177490234375)
def q11EdgeS003G011082P07LogH1 : Rat := ((7639149637914488395440949692281309908691784712972958692324189136295488959036476509669 : Rat) / 22771599036585114310528663707075751995113961149321071165783063248357563146820068359375)
def q11EdgeS003G011082P07LogH2 : Rat := ((4728447977109226563049452705911391087207877097525408371699895456 : Rat) / 23463214650020166414844953742416212274190593993584834822021484375)
def q11EdgeS003G011082P07LogH3 : Rat := ((3482395169336446378702599279386533809230669 : Rat) / 24175835909829838476724810523230858749609375)
def q11EdgeS003G011082P07LogH4 : Rat := ((398825668693773551708 : Rat) / 3558585828053772470625)
def q11EdgeS003G011082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082P07LogP1 : Rat := ((10281730063396498249 : Rat) / 970523407651028855625)
def q11EdgeS003G011082P07LogP2 : Rat := ((105713973096551359902497530235460066001 : Rat) / 941915684798565135456810799606397094140625)
def q11EdgeS003G011082P07LogP3 : Rat := ((1086922535307900723960657327545090310703630361941820932249 : Rat) / 914151220130655834344608587366865413280153012737071486572265625)
def q11EdgeS003G011082P07LogP4 : Rat := ((11175444107858384717013978186777826010872174752357646732520397741195276132001 : Rat) / 887205157269549908202415469106847480329115369454067707757781685000944018707275390625)
def q11EdgeS003G011082P07LogP5 : Rat := ((114902899655574812712105583794484205657349406966842668789820508767569673221148520199472889366249 : Rat) / 861053372518810552506938733102923207351806985628704199086043392472132532326805459340316948795318603515625)
def q11EdgeS003G011082P07LogP6 : Rat := ((1181400597760154695926108661258766675963479837907502845730990872603126969355599310940570741378467492200375448198001 : Rat) / 835672453266366780749554628176079011142426564323271524921929235294511218539574054049217854311006167333474545538425445556640625)
theorem q11EdgeS003G011082P07LogH6_exact : hsum (q11EdgeS003G011082P07LogY ^ 2) 6 0 = q11EdgeS003G011082P07LogH6 := by
  have hBridge1 : q11EdgeS003G011082P07LogY = N3.frac (-3206513693) (31153224675) := rfl
  have hInt2 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3206513693 : Int) * (-3206513693 : Int) * (970523407651028855625 : Int) = (10281730063396498249 : Int) * 31153224675 * 31153224675 := rfl
  have hBridge6 : (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) = N3.frac (10281730063396498249) (970523407651028855625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P07LogY ^ 2) = (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) := pow_two q11EdgeS003G011082P07LogY
  have hBridge8 : (q11EdgeS003G011082P07LogY ^ 2) = N3.frac (10281730063396498249) (970523407651028855625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G011082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G011082P07LogH5_exact : hsum (q11EdgeS003G011082P07LogY ^ 2) 5 1 = q11EdgeS003G011082P07LogH5 := by
  have hBridge1 : q11EdgeS003G011082P07LogY = N3.frac (-3206513693) (31153224675) := rfl
  have hInt2 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3206513693 : Int) * (-3206513693 : Int) * (970523407651028855625 : Int) = (10281730063396498249 : Int) * 31153224675 * 31153224675 := rfl
  have hBridge6 : (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) = N3.frac (10281730063396498249) (970523407651028855625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P07LogY ^ 2) = (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) := pow_two q11EdgeS003G011082P07LogY
  have hBridge8 : (q11EdgeS003G011082P07LogY ^ 2) = N3.frac (10281730063396498249) (970523407651028855625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10281730063396498249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 970523407651028855625 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G011082P07LogY ^ 2) * q11EdgeS003G011082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082P07LogY ^ 2) * q11EdgeS003G011082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082P07LogY ^ 2) * q11EdgeS003G011082P07LogH6)) = q11EdgeS003G011082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P07LogY ^ 2) 5 0 q11EdgeS003G011082P07LogH6 q11EdgeS003G011082P07LogH5 q11EdgeS003G011082P07LogH6_exact hBridge32
theorem q11EdgeS003G011082P07LogH4_exact : hsum (q11EdgeS003G011082P07LogY ^ 2) 4 2 = q11EdgeS003G011082P07LogH4 := by
  have hBridge1 : q11EdgeS003G011082P07LogY = N3.frac (-3206513693) (31153224675) := rfl
  have hInt2 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3206513693 : Int) * (-3206513693 : Int) * (970523407651028855625 : Int) = (10281730063396498249 : Int) * 31153224675 * 31153224675 := rfl
  have hBridge6 : (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) = N3.frac (10281730063396498249) (970523407651028855625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P07LogY ^ 2) = (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) := pow_two q11EdgeS003G011082P07LogY
  have hBridge8 : (q11EdgeS003G011082P07LogY ^ 2) = N3.frac (10281730063396498249) (970523407651028855625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P07LogH4 = N3.frac (398825668693773551708) (3558585828053772470625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10675757484161317411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10281730063396498249 : Int) * (1 : Int) * (10675757484161317411875 : Int) = (10281730063396498249 : Int) * 970523407651028855625 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G011082P07LogY ^ 2) * q11EdgeS003G011082P07LogH5) = N3.frac (10281730063396498249) (10675757484161317411875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10675757484161317411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3558585828053772470625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10675757484161317411875 + (10281730063396498249 : Int) * 9) * (3558585828053772470625 : Int) = (398825668693773551708 : Int) * 9 * 10675757484161317411875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082P07LogY ^ 2) * q11EdgeS003G011082P07LogH5)) = N3.frac (398825668693773551708) (3558585828053772470625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3558585828053772470625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3558585828053772470625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (398825668693773551708 : Int) * 3558585828053772470625 = (398825668693773551708 : Int) * 3558585828053772470625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082P07LogY ^ 2) * q11EdgeS003G011082P07LogH5)) = q11EdgeS003G011082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P07LogY ^ 2) 4 1 q11EdgeS003G011082P07LogH5 q11EdgeS003G011082P07LogH4 q11EdgeS003G011082P07LogH5_exact hBridge32
theorem q11EdgeS003G011082P07LogH3_exact : hsum (q11EdgeS003G011082P07LogY ^ 2) 3 3 = q11EdgeS003G011082P07LogH3 := by
  have hBridge1 : q11EdgeS003G011082P07LogY = N3.frac (-3206513693) (31153224675) := rfl
  have hInt2 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3206513693 : Int) * (-3206513693 : Int) * (970523407651028855625 : Int) = (10281730063396498249 : Int) * 31153224675 * 31153224675 := rfl
  have hBridge6 : (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) = N3.frac (10281730063396498249) (970523407651028855625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P07LogY ^ 2) = (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) := pow_two q11EdgeS003G011082P07LogY
  have hBridge8 : (q11EdgeS003G011082P07LogY ^ 2) = N3.frac (10281730063396498249) (970523407651028855625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P07LogH3 = N3.frac (3482395169336446378702599279386533809230669) (24175835909829838476724810523230858749609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P07LogH4 = N3.frac (398825668693773551708) (3558585828053772470625) := rfl
  have hInt19 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3558585828053772470625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3453690844261405496674972931890122678515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10281730063396498249 : Int) * (398825668693773551708 : Int) * (3453690844261405496674972931890122678515625 : Int) = (4100617867862983146803763928058732959292 : Int) * 970523407651028855625 * 3558585828053772470625 := rfl
  have hBridge23 : ((q11EdgeS003G011082P07LogY ^ 2) * q11EdgeS003G011082P07LogH4) = N3.frac (4100617867862983146803763928058732959292) (3453690844261405496674972931890122678515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3453690844261405496674972931890122678515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24175835909829838476724810523230858749609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3453690844261405496674972931890122678515625 + (4100617867862983146803763928058732959292 : Int) * 7) * (24175835909829838476724810523230858749609375 : Int) = (3482395169336446378702599279386533809230669 : Int) * 7 * 3453690844261405496674972931890122678515625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082P07LogY ^ 2) * q11EdgeS003G011082P07LogH4)) = N3.frac (3482395169336446378702599279386533809230669) (24175835909829838476724810523230858749609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24175835909829838476724810523230858749609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24175835909829838476724810523230858749609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3482395169336446378702599279386533809230669 : Int) * 24175835909829838476724810523230858749609375 = (3482395169336446378702599279386533809230669 : Int) * 24175835909829838476724810523230858749609375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082P07LogY ^ 2) * q11EdgeS003G011082P07LogH4)) = q11EdgeS003G011082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P07LogY ^ 2) 3 2 q11EdgeS003G011082P07LogH4 q11EdgeS003G011082P07LogH3 q11EdgeS003G011082P07LogH4_exact hBridge32
theorem q11EdgeS003G011082P07LogH2_exact : hsum (q11EdgeS003G011082P07LogY ^ 2) 2 4 = q11EdgeS003G011082P07LogH2 := by
  have hBridge1 : q11EdgeS003G011082P07LogY = N3.frac (-3206513693) (31153224675) := rfl
  have hInt2 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3206513693 : Int) * (-3206513693 : Int) * (970523407651028855625 : Int) = (10281730063396498249 : Int) * 31153224675 * 31153224675 := rfl
  have hBridge6 : (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) = N3.frac (10281730063396498249) (970523407651028855625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P07LogY ^ 2) = (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) := pow_two q11EdgeS003G011082P07LogY
  have hBridge8 : (q11EdgeS003G011082P07LogY ^ 2) = N3.frac (10281730063396498249) (970523407651028855625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P07LogH2 = N3.frac (4728447977109226563049452705911391087207877097525408371699895456) (23463214650020166414844953742416212274190593993584834822021484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P07LogH3 = N3.frac (3482395169336446378702599279386533809230669) (24175835909829838476724810523230858749609375) := rfl
  have hInt19 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24175835909829838476724810523230858749609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23463214650020166414844953742416212274190593993584834822021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10281730063396498249 : Int) * (3482395169336446378702599279386533809230669 : Int) * (23463214650020166414844953742416212274190593993584834822021484375 : Int) = (35805047105193280080461957428148632369758298808441407295598581 : Int) * 970523407651028855625 * 24175835909829838476724810523230858749609375 := rfl
  have hBridge23 : ((q11EdgeS003G011082P07LogY ^ 2) * q11EdgeS003G011082P07LogH3) = N3.frac (35805047105193280080461957428148632369758298808441407295598581) (23463214650020166414844953742416212274190593993584834822021484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23463214650020166414844953742416212274190593993584834822021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23463214650020166414844953742416212274190593993584834822021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23463214650020166414844953742416212274190593993584834822021484375 + (35805047105193280080461957428148632369758298808441407295598581 : Int) * 5) * (23463214650020166414844953742416212274190593993584834822021484375 : Int) = (4728447977109226563049452705911391087207877097525408371699895456 : Int) * 5 * 23463214650020166414844953742416212274190593993584834822021484375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082P07LogY ^ 2) * q11EdgeS003G011082P07LogH3)) = N3.frac (4728447977109226563049452705911391087207877097525408371699895456) (23463214650020166414844953742416212274190593993584834822021484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23463214650020166414844953742416212274190593993584834822021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23463214650020166414844953742416212274190593993584834822021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4728447977109226563049452705911391087207877097525408371699895456 : Int) * 23463214650020166414844953742416212274190593993584834822021484375 = (4728447977109226563049452705911391087207877097525408371699895456 : Int) * 23463214650020166414844953742416212274190593993584834822021484375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082P07LogY ^ 2) * q11EdgeS003G011082P07LogH3)) = q11EdgeS003G011082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P07LogY ^ 2) 2 3 q11EdgeS003G011082P07LogH3 q11EdgeS003G011082P07LogH2 q11EdgeS003G011082P07LogH3_exact hBridge32
theorem q11EdgeS003G011082P07LogH1_exact : hsum (q11EdgeS003G011082P07LogY ^ 2) 1 5 = q11EdgeS003G011082P07LogH1 := by
  have hBridge1 : q11EdgeS003G011082P07LogY = N3.frac (-3206513693) (31153224675) := rfl
  have hInt2 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3206513693 : Int) * (-3206513693 : Int) * (970523407651028855625 : Int) = (10281730063396498249 : Int) * 31153224675 * 31153224675 := rfl
  have hBridge6 : (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) = N3.frac (10281730063396498249) (970523407651028855625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P07LogY ^ 2) = (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) := pow_two q11EdgeS003G011082P07LogY
  have hBridge8 : (q11EdgeS003G011082P07LogY ^ 2) = N3.frac (10281730063396498249) (970523407651028855625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P07LogH1 = N3.frac (7639149637914488395440949692281309908691784712972958692324189136295488959036476509669) (22771599036585114310528663707075751995113961149321071165783063248357563146820068359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P07LogH2 = N3.frac (4728447977109226563049452705911391087207877097525408371699895456) (23463214650020166414844953742416212274190593993584834822021484375) := rfl
  have hInt19 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23463214650020166414844953742416212274190593993584834822021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22771599036585114310528663707075751995113961149321071165783063248357563146820068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10281730063396498249 : Int) * (4728447977109226563049452705911391087207877097525408371699895456 : Int) * (22771599036585114310528663707075751995113961149321071165783063248357563146820068359375 : Int) = (48616625719450291931395123256059243653797663199268303729834720176301243429787056544 : Int) * 970523407651028855625 * 23463214650020166414844953742416212274190593993584834822021484375 := rfl
  have hBridge23 : ((q11EdgeS003G011082P07LogY ^ 2) * q11EdgeS003G011082P07LogH2) = N3.frac (48616625719450291931395123256059243653797663199268303729834720176301243429787056544) (22771599036585114310528663707075751995113961149321071165783063248357563146820068359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22771599036585114310528663707075751995113961149321071165783063248357563146820068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22771599036585114310528663707075751995113961149321071165783063248357563146820068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22771599036585114310528663707075751995113961149321071165783063248357563146820068359375 + (48616625719450291931395123256059243653797663199268303729834720176301243429787056544 : Int) * 3) * (22771599036585114310528663707075751995113961149321071165783063248357563146820068359375 : Int) = (7639149637914488395440949692281309908691784712972958692324189136295488959036476509669 : Int) * 3 * 22771599036585114310528663707075751995113961149321071165783063248357563146820068359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082P07LogY ^ 2) * q11EdgeS003G011082P07LogH2)) = N3.frac (7639149637914488395440949692281309908691784712972958692324189136295488959036476509669) (22771599036585114310528663707075751995113961149321071165783063248357563146820068359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22771599036585114310528663707075751995113961149321071165783063248357563146820068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22771599036585114310528663707075751995113961149321071165783063248357563146820068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7639149637914488395440949692281309908691784712972958692324189136295488959036476509669 : Int) * 22771599036585114310528663707075751995113961149321071165783063248357563146820068359375 = (7639149637914488395440949692281309908691784712972958692324189136295488959036476509669 : Int) * 22771599036585114310528663707075751995113961149321071165783063248357563146820068359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082P07LogY ^ 2) * q11EdgeS003G011082P07LogH2)) = q11EdgeS003G011082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P07LogY ^ 2) 1 4 q11EdgeS003G011082P07LogH2 q11EdgeS003G011082P07LogH1 q11EdgeS003G011082P07LogH2_exact hBridge32
theorem q11EdgeS003G011082P07LogH0_exact : hsum (q11EdgeS003G011082P07LogY ^ 2) 0 6 = q11EdgeS003G011082P07LogH0 := by
  have hBridge1 : q11EdgeS003G011082P07LogY = N3.frac (-3206513693) (31153224675) := rfl
  have hInt2 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3206513693 : Int) * (-3206513693 : Int) * (970523407651028855625 : Int) = (10281730063396498249 : Int) * 31153224675 * 31153224675 := rfl
  have hBridge6 : (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) = N3.frac (10281730063396498249) (970523407651028855625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P07LogY ^ 2) = (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) := pow_two q11EdgeS003G011082P07LogY
  have hBridge8 : (q11EdgeS003G011082P07LogY ^ 2) = N3.frac (10281730063396498249) (970523407651028855625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P07LogH0 = N3.frac (22178913569140400717092046072894618154640148700548794981220752601942004867068969356163382215555537880303956) (22100369894649470847678094149641695655363045964470074443208447073451401663054673456401468352413177490234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P07LogH1 = N3.frac (7639149637914488395440949692281309908691784712972958692324189136295488959036476509669) (22771599036585114310528663707075751995113961149321071165783063248357563146820068359375) := rfl
  have hInt19 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22771599036585114310528663707075751995113961149321071165783063248357563146820068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22100369894649470847678094149641695655363045964470074443208447073451401663054673456401468352413177490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10281730063396498249 : Int) * (7639149637914488395440949692281309908691784712972958692324189136295488959036476509669 : Int) * (22100369894649470847678094149641695655363045964470074443208447073451401663054673456401468352413177490234375 : Int) = (78543674490929869413951923252922499277102736078720538012305528490603204014295899761913863142360390069581 : Int) * 970523407651028855625 * 22771599036585114310528663707075751995113961149321071165783063248357563146820068359375 := rfl
  have hBridge23 : ((q11EdgeS003G011082P07LogY ^ 2) * q11EdgeS003G011082P07LogH1) = N3.frac (78543674490929869413951923252922499277102736078720538012305528490603204014295899761913863142360390069581) (22100369894649470847678094149641695655363045964470074443208447073451401663054673456401468352413177490234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22100369894649470847678094149641695655363045964470074443208447073451401663054673456401468352413177490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22100369894649470847678094149641695655363045964470074443208447073451401663054673456401468352413177490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22100369894649470847678094149641695655363045964470074443208447073451401663054673456401468352413177490234375 + (78543674490929869413951923252922499277102736078720538012305528490603204014295899761913863142360390069581 : Int) * 1) * (22100369894649470847678094149641695655363045964470074443208447073451401663054673456401468352413177490234375 : Int) = (22178913569140400717092046072894618154640148700548794981220752601942004867068969356163382215555537880303956 : Int) * 1 * 22100369894649470847678094149641695655363045964470074443208447073451401663054673456401468352413177490234375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082P07LogY ^ 2) * q11EdgeS003G011082P07LogH1)) = N3.frac (22178913569140400717092046072894618154640148700548794981220752601942004867068969356163382215555537880303956) (22100369894649470847678094149641695655363045964470074443208447073451401663054673456401468352413177490234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22100369894649470847678094149641695655363045964470074443208447073451401663054673456401468352413177490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22100369894649470847678094149641695655363045964470074443208447073451401663054673456401468352413177490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22178913569140400717092046072894618154640148700548794981220752601942004867068969356163382215555537880303956 : Int) * 22100369894649470847678094149641695655363045964470074443208447073451401663054673456401468352413177490234375 = (22178913569140400717092046072894618154640148700548794981220752601942004867068969356163382215555537880303956 : Int) * 22100369894649470847678094149641695655363045964470074443208447073451401663054673456401468352413177490234375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082P07LogY ^ 2) * q11EdgeS003G011082P07LogH1)) = q11EdgeS003G011082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P07LogY ^ 2) 0 5 q11EdgeS003G011082P07LogH1 q11EdgeS003G011082P07LogH0 q11EdgeS003G011082P07LogH1_exact hBridge32
theorem q11EdgeS003G011082P07LogP0_exact : (q11EdgeS003G011082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G011082P07LogP0 := by
  have hBridge1 : q11EdgeS003G011082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G011082P07LogP1_exact : (q11EdgeS003G011082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G011082P07LogP1 := by
  have hBridge1 : q11EdgeS003G011082P07LogP1 = N3.frac (10281730063396498249) (970523407651028855625) := rfl
  have hBridge2 : q11EdgeS003G011082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082P07LogY = N3.frac (-3206513693) (31153224675) := rfl
  have hInt4 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3206513693 : Int) * (-3206513693 : Int) * (970523407651028855625 : Int) = (10281730063396498249 : Int) * 31153224675 * 31153224675 := rfl
  have hBridge8 : (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) = N3.frac (10281730063396498249) (970523407651028855625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P07LogY ^ 2) = (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) := pow_two q11EdgeS003G011082P07LogY
  have hBridge10 : (q11EdgeS003G011082P07LogY ^ 2) = N3.frac (10281730063396498249) (970523407651028855625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10281730063396498249 : Int) * (970523407651028855625 : Int) = (10281730063396498249 : Int) * 1 * 970523407651028855625 := rfl
  have hBridge15 : (q11EdgeS003G011082P07LogP0 * (q11EdgeS003G011082P07LogY ^ 2)) = N3.frac (10281730063396498249) (970523407651028855625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10281730063396498249 : Int) * 970523407651028855625 = (10281730063396498249 : Int) * 970523407651028855625 := rfl
  have hBridge19 : (q11EdgeS003G011082P07LogP0 * (q11EdgeS003G011082P07LogY ^ 2)) = q11EdgeS003G011082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P07LogY ^ 2) 0 q11EdgeS003G011082P07LogP0 q11EdgeS003G011082P07LogP1 q11EdgeS003G011082P07LogP0_exact hBridge19
theorem q11EdgeS003G011082P07LogP2_exact : (q11EdgeS003G011082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G011082P07LogP2 := by
  have hBridge1 : q11EdgeS003G011082P07LogP2 = N3.frac (105713973096551359902497530235460066001) (941915684798565135456810799606397094140625) := rfl
  have hBridge2 : q11EdgeS003G011082P07LogP1 = N3.frac (10281730063396498249) (970523407651028855625) := rfl
  have hBridge3 : q11EdgeS003G011082P07LogY = N3.frac (-3206513693) (31153224675) := rfl
  have hInt4 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3206513693 : Int) * (-3206513693 : Int) * (970523407651028855625 : Int) = (10281730063396498249 : Int) * 31153224675 * 31153224675 := rfl
  have hBridge8 : (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) = N3.frac (10281730063396498249) (970523407651028855625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P07LogY ^ 2) = (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) := pow_two q11EdgeS003G011082P07LogY
  have hBridge10 : (q11EdgeS003G011082P07LogY ^ 2) = N3.frac (10281730063396498249) (970523407651028855625) := hBridge9.trans hBridge8
  have hInt11 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (941915684798565135456810799606397094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10281730063396498249 : Int) * (10281730063396498249 : Int) * (941915684798565135456810799606397094140625 : Int) = (105713973096551359902497530235460066001 : Int) * 970523407651028855625 * 970523407651028855625 := rfl
  have hBridge15 : (q11EdgeS003G011082P07LogP1 * (q11EdgeS003G011082P07LogY ^ 2)) = N3.frac (105713973096551359902497530235460066001) (941915684798565135456810799606397094140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (941915684798565135456810799606397094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (941915684798565135456810799606397094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105713973096551359902497530235460066001 : Int) * 941915684798565135456810799606397094140625 = (105713973096551359902497530235460066001 : Int) * 941915684798565135456810799606397094140625 := rfl
  have hBridge19 : (q11EdgeS003G011082P07LogP1 * (q11EdgeS003G011082P07LogY ^ 2)) = q11EdgeS003G011082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P07LogY ^ 2) 1 q11EdgeS003G011082P07LogP1 q11EdgeS003G011082P07LogP2 q11EdgeS003G011082P07LogP1_exact hBridge19
theorem q11EdgeS003G011082P07LogP3_exact : (q11EdgeS003G011082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G011082P07LogP3 := by
  have hBridge1 : q11EdgeS003G011082P07LogP3 = N3.frac (1086922535307900723960657327545090310703630361941820932249) (914151220130655834344608587366865413280153012737071486572265625) := rfl
  have hBridge2 : q11EdgeS003G011082P07LogP2 = N3.frac (105713973096551359902497530235460066001) (941915684798565135456810799606397094140625) := rfl
  have hBridge3 : q11EdgeS003G011082P07LogY = N3.frac (-3206513693) (31153224675) := rfl
  have hInt4 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3206513693 : Int) * (-3206513693 : Int) * (970523407651028855625 : Int) = (10281730063396498249 : Int) * 31153224675 * 31153224675 := rfl
  have hBridge8 : (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) = N3.frac (10281730063396498249) (970523407651028855625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P07LogY ^ 2) = (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) := pow_two q11EdgeS003G011082P07LogY
  have hBridge10 : (q11EdgeS003G011082P07LogY ^ 2) = N3.frac (10281730063396498249) (970523407651028855625) := hBridge9.trans hBridge8
  have hInt11 : (941915684798565135456810799606397094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (914151220130655834344608587366865413280153012737071486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (105713973096551359902497530235460066001 : Int) * (10281730063396498249 : Int) * (914151220130655834344608587366865413280153012737071486572265625 : Int) = (1086922535307900723960657327545090310703630361941820932249 : Int) * 941915684798565135456810799606397094140625 * 970523407651028855625 := rfl
  have hBridge15 : (q11EdgeS003G011082P07LogP2 * (q11EdgeS003G011082P07LogY ^ 2)) = N3.frac (1086922535307900723960657327545090310703630361941820932249) (914151220130655834344608587366865413280153012737071486572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (914151220130655834344608587366865413280153012737071486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (914151220130655834344608587366865413280153012737071486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1086922535307900723960657327545090310703630361941820932249 : Int) * 914151220130655834344608587366865413280153012737071486572265625 = (1086922535307900723960657327545090310703630361941820932249 : Int) * 914151220130655834344608587366865413280153012737071486572265625 := rfl
  have hBridge19 : (q11EdgeS003G011082P07LogP2 * (q11EdgeS003G011082P07LogY ^ 2)) = q11EdgeS003G011082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P07LogY ^ 2) 2 q11EdgeS003G011082P07LogP2 q11EdgeS003G011082P07LogP3 q11EdgeS003G011082P07LogP2_exact hBridge19
theorem q11EdgeS003G011082P07LogP4_exact : (q11EdgeS003G011082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G011082P07LogP4 := by
  have hBridge1 : q11EdgeS003G011082P07LogP4 = N3.frac (11175444107858384717013978186777826010872174752357646732520397741195276132001) (887205157269549908202415469106847480329115369454067707757781685000944018707275390625) := rfl
  have hBridge2 : q11EdgeS003G011082P07LogP3 = N3.frac (1086922535307900723960657327545090310703630361941820932249) (914151220130655834344608587366865413280153012737071486572265625) := rfl
  have hBridge3 : q11EdgeS003G011082P07LogY = N3.frac (-3206513693) (31153224675) := rfl
  have hInt4 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3206513693 : Int) * (-3206513693 : Int) * (970523407651028855625 : Int) = (10281730063396498249 : Int) * 31153224675 * 31153224675 := rfl
  have hBridge8 : (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) = N3.frac (10281730063396498249) (970523407651028855625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P07LogY ^ 2) = (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) := pow_two q11EdgeS003G011082P07LogY
  have hBridge10 : (q11EdgeS003G011082P07LogY ^ 2) = N3.frac (10281730063396498249) (970523407651028855625) := hBridge9.trans hBridge8
  have hInt11 : (914151220130655834344608587366865413280153012737071486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (887205157269549908202415469106847480329115369454067707757781685000944018707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1086922535307900723960657327545090310703630361941820932249 : Int) * (10281730063396498249 : Int) * (887205157269549908202415469106847480329115369454067707757781685000944018707275390625 : Int) = (11175444107858384717013978186777826010872174752357646732520397741195276132001 : Int) * 914151220130655834344608587366865413280153012737071486572265625 * 970523407651028855625 := rfl
  have hBridge15 : (q11EdgeS003G011082P07LogP3 * (q11EdgeS003G011082P07LogY ^ 2)) = N3.frac (11175444107858384717013978186777826010872174752357646732520397741195276132001) (887205157269549908202415469106847480329115369454067707757781685000944018707275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (887205157269549908202415469106847480329115369454067707757781685000944018707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (887205157269549908202415469106847480329115369454067707757781685000944018707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11175444107858384717013978186777826010872174752357646732520397741195276132001 : Int) * 887205157269549908202415469106847480329115369454067707757781685000944018707275390625 = (11175444107858384717013978186777826010872174752357646732520397741195276132001 : Int) * 887205157269549908202415469106847480329115369454067707757781685000944018707275390625 := rfl
  have hBridge19 : (q11EdgeS003G011082P07LogP3 * (q11EdgeS003G011082P07LogY ^ 2)) = q11EdgeS003G011082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P07LogY ^ 2) 3 q11EdgeS003G011082P07LogP3 q11EdgeS003G011082P07LogP4 q11EdgeS003G011082P07LogP3_exact hBridge19
theorem q11EdgeS003G011082P07LogP5_exact : (q11EdgeS003G011082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G011082P07LogP5 := by
  have hBridge1 : q11EdgeS003G011082P07LogP5 = N3.frac (114902899655574812712105583794484205657349406966842668789820508767569673221148520199472889366249) (861053372518810552506938733102923207351806985628704199086043392472132532326805459340316948795318603515625) := rfl
  have hBridge2 : q11EdgeS003G011082P07LogP4 = N3.frac (11175444107858384717013978186777826010872174752357646732520397741195276132001) (887205157269549908202415469106847480329115369454067707757781685000944018707275390625) := rfl
  have hBridge3 : q11EdgeS003G011082P07LogY = N3.frac (-3206513693) (31153224675) := rfl
  have hInt4 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3206513693 : Int) * (-3206513693 : Int) * (970523407651028855625 : Int) = (10281730063396498249 : Int) * 31153224675 * 31153224675 := rfl
  have hBridge8 : (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) = N3.frac (10281730063396498249) (970523407651028855625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P07LogY ^ 2) = (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) := pow_two q11EdgeS003G011082P07LogY
  have hBridge10 : (q11EdgeS003G011082P07LogY ^ 2) = N3.frac (10281730063396498249) (970523407651028855625) := hBridge9.trans hBridge8
  have hInt11 : (887205157269549908202415469106847480329115369454067707757781685000944018707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (861053372518810552506938733102923207351806985628704199086043392472132532326805459340316948795318603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11175444107858384717013978186777826010872174752357646732520397741195276132001 : Int) * (10281730063396498249 : Int) * (861053372518810552506938733102923207351806985628704199086043392472132532326805459340316948795318603515625 : Int) = (114902899655574812712105583794484205657349406966842668789820508767569673221148520199472889366249 : Int) * 887205157269549908202415469106847480329115369454067707757781685000944018707275390625 * 970523407651028855625 := rfl
  have hBridge15 : (q11EdgeS003G011082P07LogP4 * (q11EdgeS003G011082P07LogY ^ 2)) = N3.frac (114902899655574812712105583794484205657349406966842668789820508767569673221148520199472889366249) (861053372518810552506938733102923207351806985628704199086043392472132532326805459340316948795318603515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (861053372518810552506938733102923207351806985628704199086043392472132532326805459340316948795318603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (861053372518810552506938733102923207351806985628704199086043392472132532326805459340316948795318603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114902899655574812712105583794484205657349406966842668789820508767569673221148520199472889366249 : Int) * 861053372518810552506938733102923207351806985628704199086043392472132532326805459340316948795318603515625 = (114902899655574812712105583794484205657349406966842668789820508767569673221148520199472889366249 : Int) * 861053372518810552506938733102923207351806985628704199086043392472132532326805459340316948795318603515625 := rfl
  have hBridge19 : (q11EdgeS003G011082P07LogP4 * (q11EdgeS003G011082P07LogY ^ 2)) = q11EdgeS003G011082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P07LogY ^ 2) 4 q11EdgeS003G011082P07LogP4 q11EdgeS003G011082P07LogP5 q11EdgeS003G011082P07LogP4_exact hBridge19
theorem q11EdgeS003G011082P07LogP6_exact : (q11EdgeS003G011082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G011082P07LogP6 := by
  have hBridge1 : q11EdgeS003G011082P07LogP6 = N3.frac (1181400597760154695926108661258766675963479837907502845730990872603126969355599310940570741378467492200375448198001) (835672453266366780749554628176079011142426564323271524921929235294511218539574054049217854311006167333474545538425445556640625) := rfl
  have hBridge2 : q11EdgeS003G011082P07LogP5 = N3.frac (114902899655574812712105583794484205657349406966842668789820508767569673221148520199472889366249) (861053372518810552506938733102923207351806985628704199086043392472132532326805459340316948795318603515625) := rfl
  have hBridge3 : q11EdgeS003G011082P07LogY = N3.frac (-3206513693) (31153224675) := rfl
  have hInt4 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3206513693 : Int) * (-3206513693 : Int) * (970523407651028855625 : Int) = (10281730063396498249 : Int) * 31153224675 * 31153224675 := rfl
  have hBridge8 : (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) = N3.frac (10281730063396498249) (970523407651028855625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P07LogY ^ 2) = (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) := pow_two q11EdgeS003G011082P07LogY
  have hBridge10 : (q11EdgeS003G011082P07LogY ^ 2) = N3.frac (10281730063396498249) (970523407651028855625) := hBridge9.trans hBridge8
  have hInt11 : (861053372518810552506938733102923207351806985628704199086043392472132532326805459340316948795318603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (835672453266366780749554628176079011142426564323271524921929235294511218539574054049217854311006167333474545538425445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114902899655574812712105583794484205657349406966842668789820508767569673221148520199472889366249 : Int) * (10281730063396498249 : Int) * (835672453266366780749554628176079011142426564323271524921929235294511218539574054049217854311006167333474545538425445556640625 : Int) = (1181400597760154695926108661258766675963479837907502845730990872603126969355599310940570741378467492200375448198001 : Int) * 861053372518810552506938733102923207351806985628704199086043392472132532326805459340316948795318603515625 * 970523407651028855625 := rfl
  have hBridge15 : (q11EdgeS003G011082P07LogP5 * (q11EdgeS003G011082P07LogY ^ 2)) = N3.frac (1181400597760154695926108661258766675963479837907502845730990872603126969355599310940570741378467492200375448198001) (835672453266366780749554628176079011142426564323271524921929235294511218539574054049217854311006167333474545538425445556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (835672453266366780749554628176079011142426564323271524921929235294511218539574054049217854311006167333474545538425445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (835672453266366780749554628176079011142426564323271524921929235294511218539574054049217854311006167333474545538425445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1181400597760154695926108661258766675963479837907502845730990872603126969355599310940570741378467492200375448198001 : Int) * 835672453266366780749554628176079011142426564323271524921929235294511218539574054049217854311006167333474545538425445556640625 = (1181400597760154695926108661258766675963479837907502845730990872603126969355599310940570741378467492200375448198001 : Int) * 835672453266366780749554628176079011142426564323271524921929235294511218539574054049217854311006167333474545538425445556640625 := rfl
  have hBridge19 : (q11EdgeS003G011082P07LogP5 * (q11EdgeS003G011082P07LogY ^ 2)) = q11EdgeS003G011082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P07LogY ^ 2) 5 q11EdgeS003G011082P07LogP5 q11EdgeS003G011082P07LogP6 q11EdgeS003G011082P07LogP5_exact hBridge19
def q11EdgeS003G011082P07LogPositive : QI := ⟨((534979714091 : Rat) / 1099511627776), ((267489857047 : Rat) / 549755813888)⟩
theorem q11EdgeS003G011082P07LogPositive_exact : logPos q11EdgeS003G011082P07LogArgument q11EdgeS003G011082P07LogK = q11EdgeS003G011082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G011082P07LogArgument q11EdgeS003G011082P07LogK q11EdgeS003G011082P07LogDown q11EdgeS003G011082P07LogUp q11EdgeS003G011082P07LogY q11EdgeS003G011082P07LogH0 q11EdgeS003G011082P07LogP6 q11EdgeS003G011082P07LogPositive
    q11EdgeS003G011082P07LogDown_exact q11EdgeS003G011082P07LogUp_exact q11EdgeS003G011082P07LogY_exact q11EdgeS003G011082P07LogH0_exact q11EdgeS003G011082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P07LogDown = N3.frac (13973355491) (17179869184) := rfl
  have hBridge5 : q11EdgeS003G011082P07LogUp = N3.frac (894294751425) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G011082P07LogY = N3.frac (-3206513693) (31153224675) := rfl
  have hBridge7 : q11EdgeS003G011082P07LogH0 = N3.frac (22178913569140400717092046072894618154640148700548794981220752601942004867068969356163382215555537880303956) (22100369894649470847678094149641695655363045964470074443208447073451401663054673456401468352413177490234375) := rfl
  have hBridge8 : q11EdgeS003G011082P07LogP6 = N3.frac (1181400597760154695926108661258766675963479837907502845730990872603126969355599310940570741378467492200375448198001) (835672453266366780749554628176079011142426564323271524921929235294511218539574054049217854311006167333474545538425445556640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (13973355491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13973355490 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G011082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (31153224675 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31153224674 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-3206513693 : Int) * 1 < (0 : Int) * 31153224675 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3206513692 rfl
  have hBridge16 : q11EdgeS003G011082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G011082P07LogY) = N3.frac (3206513693) (31153224675) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3206513693) (31153224675))
  have hInt18 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22100369894649470847678094149641695655363045964470074443208447073451401663054673456401468352413177490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (688497788728621045687578369119590815499496339623488296443248279537077743702810888996033760582629796783924102783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-3206513693 : Int) * (22178913569140400717092046072894618154640148700548794981220752601942004867068969356163382215555537880303956 : Int) * (688497788728621045687578369119590815499496339623488296443248279537077743702810888996033760582629796783924102783203125 : Int) = (-71116990055312197138862664874123469258860028295865867721934021073892416998129295015935279019371509815174829916069508 : Int) * 31153224675 * 22100369894649470847678094149641695655363045964470074443208447073451401663054673456401468352413177490234375 := rfl
  have hBridge22 : (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogH0) = N3.frac (-71116990055312197138862664874123469258860028295865867721934021073892416998129295015935279019371509815174829916069508) (688497788728621045687578369119590815499496339623488296443248279537077743702810888996033760582629796783924102783203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (688497788728621045687578369119590815499496339623488296443248279537077743702810888996033760582629796783924102783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (688497788728621045687578369119590815499496339623488296443248279537077743702810888996033760582629796783924102783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-71116990055312197138862664874123469258860028295865867721934021073892416998129295015935279019371509815174829916069508 : Int) * (688497788728621045687578369119590815499496339623488296443248279537077743702810888996033760582629796783924102783203125 : Int) = (-142233980110624394277725329748246938517720056591731735443868042147784833996258590031870558038743019630349659832139016 : Int) * 1 * 688497788728621045687578369119590815499496339623488296443248279537077743702810888996033760582629796783924102783203125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogH0)) = N3.frac (-142233980110624394277725329748246938517720056591731735443868042147784833996258590031870558038743019630349659832139016) (688497788728621045687578369119590815499496339623488296443248279537077743702810888996033760582629796783924102783203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (835672453266366780749554628176079011142426564323271524921929235294511218539574054049217854311006167333474545538425445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26033891691315561941647340237755474894671843183051217146922723301580847785471375884595877323372192456250378165552086751163005828857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3206513693 : Int) * (1181400597760154695926108661258766675963479837907502845730990872603126969355599310940570741378467492200375448198001 : Int) * (26033891691315561941647340237755474894671843183051217146922723301580847785471375884595877323372192456250378165552086751163005828857421875 : Int) = (3788177193636321162285318738532133962768992068179828342272888827459945181856320576752304791465217709095874574387902381727693 : Int) * 31153224675 * 835672453266366780749554628176079011142426564323271524921929235294511218539574054049217854311006167333474545538425445556640625 := rfl
  have hBridge32 : ((-q11EdgeS003G011082P07LogY) * q11EdgeS003G011082P07LogP6) = N3.frac (3788177193636321162285318738532133962768992068179828342272888827459945181856320576752304791465217709095874574387902381727693) (26033891691315561941647340237755474894671843183051217146922723301580847785471375884595877323372192456250378165552086751163005828857421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (31153224675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-3206513693 : Int) * (-3206513693 : Int) * (970523407651028855625 : Int) = (10281730063396498249 : Int) * 31153224675 * 31153224675 := rfl
  have hBridge37 : (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) = N3.frac (10281730063396498249) (970523407651028855625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G011082P07LogY ^ 2) = (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogY) := pow_two q11EdgeS003G011082P07LogY
  have hBridge39 : (q11EdgeS003G011082P07LogY ^ 2) = N3.frac (10281730063396498249) (970523407651028855625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 970523407651028855625 - (10281730063396498249 : Int) * 1) * (970523407651028855625 : Int) = (960241677587632357376 : Int) * 1 * 970523407651028855625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G011082P07LogY ^ 2)) = N3.frac (960241677587632357376) (970523407651028855625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26033891691315561941647340237755474894671843183051217146922723301580847785471375884595877323372192456250378165552086751163005828857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (970523407651028855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25758088506395312316128441229797874314630828197087295975071613266337946194641267565987462589691266614774712538398720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (960241677587632357376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3788177193636321162285318738532133962768992068179828342272888827459945181856320576752304791465217709095874574387902381727693 : Int) * 970523407651028855625 * (25758088506395312316128441229797874314630828197087295975071613266337946194641267565987462589691266614774712538398720000000000000000000000 : Int) = (3788177193636321162285318738532133962768992068179828342272888827459945181856320576752304791465217709095874574387902381727693 : Int) * 26033891691315561941647340237755474894671843183051217146922723301580847785471375884595877323372192456250378165552086751163005828857421875 * (960241677587632357376 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G011082P07LogY) * q11EdgeS003G011082P07LogP6) / ((1 : Rat) - (q11EdgeS003G011082P07LogY ^ 2))) = N3.frac (3788177193636321162285318738532133962768992068179828342272888827459945181856320576752304791465217709095874574387902381727693) (25758088506395312316128441229797874314630828197087295975071613266337946194641267565987462589691266614774712538398720000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25758088506395312316128441229797874314630828197087295975071613266337946194641267565987462589691266614774712538398720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12879044253197656158064220614898937157315414098543647987535806633168973097320633782993731294845633307387356269199360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3788177193636321162285318738532133962768992068179828342272888827459945181856320576752304791465217709095874574387902381727693 : Int) * (12879044253197656158064220614898937157315414098543647987535806633168973097320633782993731294845633307387356269199360000000000000000000000 : Int) = (3788177193636321162285318738532133962768992068179828342272888827459945181856320576752304791465217709095874574387902381727693 : Int) * 1 * 25758088506395312316128441229797874314630828197087295975071613266337946194641267565987462589691266614774712538398720000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G011082P07LogY) * q11EdgeS003G011082P07LogP6) / ((1 : Rat) - (q11EdgeS003G011082P07LogY ^ 2)))) = N3.frac (3788177193636321162285318738532133962768992068179828342272888827459945181856320576752304791465217709095874574387902381727693) (12879044253197656158064220614898937157315414098543647987535806633168973097320633782993731294845633307387356269199360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G011082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G011082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G011082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G011082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((894294751425 : Int) * 17179869184 - (13973355491 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge71 : (q11EdgeS003G011082P07LogUp - q11EdgeS003G011082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (894294751424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13973355491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 17179869184 * (894294751424 : Int) = (1 : Int) * 1099511627776 * (13973355491 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G011082P07LogUp - q11EdgeS003G011082P07LogDown) / q11EdgeS003G011082P07LogDown) = N3.frac (1) (894294751424) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (688497788728621045687578369119590815499496339623488296443248279537077743702810888996033760582629796783924102783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12879044253197656158064220614898937157315414098543647987535806633168973097320633782993731294845633307387356269199360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (198337281499243904834188997469443632222657377117572179008051422150802185698737760258103461940622752933765286545670144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-142233980110624394277725329748246938517720056591731735443868042147784833996258590031870558038743019630349659832139016 : Int) * 12879044253197656158064220614898937157315414098543647987535806633168973097320633782993731294845633307387356269199360000000000000000000000 - (3788177193636321162285318738532133962768992068179828342272888827459945181856320576752304791465217709095874574387902381727693 : Int) * 688497788728621045687578369119590815499496339623488296443248279537077743702810888996033760582629796783924102783203125) * (198337281499243904834188997469443632222657377117572179008051422150802185698737760258103461940622752933765286545670144000000000000000000000 : Int) = (-40973698701475908801700844682563128434381601995843289872022660110801205136814829674450926373651923233714383918371993051432387222866101077 : Int) * 688497788728621045687578369119590815499496339623488296443248279537077743702810888996033760582629796783924102783203125 * 12879044253197656158064220614898937157315414098543647987535806633168973097320633782993731294845633307387356269199360000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082P07LogY) * q11EdgeS003G011082P07LogP6) / ((1 : Rat) - (q11EdgeS003G011082P07LogY ^ 2))))) = N3.frac (-40973698701475908801700844682563128434381601995843289872022660110801205136814829674450926373651923233714383918371993051432387222866101077) (198337281499243904834188997469443632222657377117572179008051422150802185698737760258103461940622752933765286545670144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G011082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (198337281499243904834188997469443632222657377117572179008051422150802185698737760258103461940622752933765286545670144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (198337281499243904834188997469443632222657377117572179008051422150802185698737760258103461940622752933765286545670144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-40973698701475908801700844682563128434381601995843289872022660110801205136814829674450926373651923233714383918371993051432387222866101077 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 198337281499243904834188997469443632222657377117572179008051422150802185698737760258103461940622752933765286545670144000000000000000000000) * (198337281499243904834188997469443632222657377117572179008051422150802185698737760258103461940622752933765286545670144000000000000000000000 : Int) = (96503228769649206424326384444340121677995135707154630921939989810511130328579395913809167932793374184102641905818756354030468660832844971 : Int) * 198337281499243904834188997469443632222657377117572179008051422150802185698737760258103461940622752933765286545670144000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082P07LogY) * q11EdgeS003G011082P07LogP6) / ((1 : Rat) - (q11EdgeS003G011082P07LogY ^ 2))))) + ((q11EdgeS003G011082P07LogK : Rat) * L2.lo)) = N3.frac (96503228769649206424326384444340121677995135707154630921939989810511130328579395913809167932793374184102641905818756354030468660832844971) (198337281499243904834188997469443632222657377117572179008051422150802185698737760258103461940622752933765286545670144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (688497788728621045687578369119590815499496339623488296443248279537077743702810888996033760582629796783924102783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12879044253197656158064220614898937157315414098543647987535806633168973097320633782993731294845633307387356269199360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (991686407496219524170944987347218161113286885587860895040257110754010928493688801290517309703113764668826432728350720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-142233980110624394277725329748246938517720056591731735443868042147784833996258590031870558038743019630349659832139016 : Int) * 12879044253197656158064220614898937157315414098543647987535806633168973097320633782993731294845633307387356269199360000000000000000000000 + (3788177193636321162285318738532133962768992068179828342272888827459945181856320576752304791465217709095874574387902381727693 : Int) * 688497788728621045687578369119590815499496339623488296443248279537077743702810888996033760582629796783924102783203125) * (991686407496219524170944987347218161113286885587860895040257110754010928493688801290517309703113764668826432728350720000000000000000000000 : Int) = (-204868493506796164720684229953823703086174061348950024581613606989296000804645316814248758499439761230686276064659200572706199147544440663 : Int) * 688497788728621045687578369119590815499496339623488296443248279537077743702810888996033760582629796783924102783203125 * 12879044253197656158064220614898937157315414098543647987535806633168973097320633782993731294845633307387356269199360000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P07LogY) * q11EdgeS003G011082P07LogP6) / ((1 : Rat) - (q11EdgeS003G011082P07LogY ^ 2))))) = N3.frac (-204868493506796164720684229953823703086174061348950024581613606989296000804645316814248758499439761230686276064659200572706199147544440663) (991686407496219524170944987347218161113286885587860895040257110754010928493688801290517309703113764668826432728350720000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (991686407496219524170944987347218161113286885587860895040257110754010928493688801290517309703113764668826432728350720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (894294751424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (991686407496219524170944987347218161113286885587860895040257110754010928493688801290517309703113764668826432728350720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-204868493506796164720684229953823703086174061348950024581613606989296000804645316814248758499439761230686276064659200572706199147544440663 : Int) * 894294751424 + (1 : Int) * 991686407496219524170944987347218161113286885587860895040257110754010928493688801290517309703113764668826432728350720000000000000000000000) * (991686407496219524170944987347218161113286885587860895040257110754010928493688801290517309703113764668826432728350720000000000000000000000 : Int) = (-204868493505687261413450075649921651487871939274397909575430635294297561624412811216018867482623267002405917733585920572706199147544440663 : Int) * 991686407496219524170944987347218161113286885587860895040257110754010928493688801290517309703113764668826432728350720000000000000000000000 * 894294751424 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P07LogY) * q11EdgeS003G011082P07LogP6) / ((1 : Rat) - (q11EdgeS003G011082P07LogY ^ 2))))) + ((q11EdgeS003G011082P07LogUp - q11EdgeS003G011082P07LogDown) / q11EdgeS003G011082P07LogDown)) = N3.frac (-204868493505687261413450075649921651487871939274397909575430635294297561624412811216018867482623267002405917733585920572706199147544440663) (991686407496219524170944987347218161113286885587860895040257110754010928493688801290517309703113764668826432728350720000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G011082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (991686407496219524170944987347218161113286885587860895040257110754010928493688801290517309703113764668826432728350720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (991686407496219524170944987347218161113286885587860895040257110754010928493688801290517309703113764668826432728350720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-204868493505687261413450075649921651487871939274397909575430635294297561624412811216018867482623267002405917733585920572706199147544440663 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 991686407496219524170944987347218161113286885587860895040257110754010928493688801290517309703113764668826432728350720000000000000000000000) * (991686407496219524170944987347218161113286885587860895040257110754010928493688801290517309703113764668826432728350720000000000000000000000 : Int) = (482516143849938314717677756392090818598182694227938912555495901197851976597598573836035614978096908887969728697070940219276906703678640297 : Int) * 991686407496219524170944987347218161113286885587860895040257110754010928493688801290517309703113764668826432728350720000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P07LogY) * q11EdgeS003G011082P07LogP6) / ((1 : Rat) - (q11EdgeS003G011082P07LogY ^ 2))))) + ((q11EdgeS003G011082P07LogUp - q11EdgeS003G011082P07LogDown) / q11EdgeS003G011082P07LogDown)) + ((q11EdgeS003G011082P07LogK : Rat) * L2.hi)) = N3.frac (482516143849938314717677756392090818598182694227938912555495901197851976597598573836035614978096908887969728697070940219276906703678640297) (991686407496219524170944987347218161113286885587860895040257110754010928493688801290517309703113764668826432728350720000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (198337281499243904834188997469443632222657377117572179008051422150802185698737760258103461940622752933765286545670144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (534979714091 : Int) * 198337281499243904834188997469443632222657377117572179008051422150802185698737760258103461940622752933765286545670144000000000000000000000 ≤ (96503228769649206424326384444340121677995135707154630921939989810511130328579395913809167932793374184102641905818756354030468660832844971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105024659248896896640295581040537718972879076535519979081849110733397292381188795526123436835067247425509033737184431572476229909265514496 rfl
  have hInt115 : (96503228769649206424326384444340121677995135707154630921939989810511130328579395913809167932793374184102641905818756354030468660832844971 : Int) * 1099511627776 < ((534979714091 : Int)+1) * 198337281499243904834188997469443632222657377117572179008051422150802185698737760258103461940622752933765286545670144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93312622250347008193893416428905913249778300582052199926202311417404893317548964731980025105555505508256252808485712427523770090734485503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082P07LogY) * q11EdgeS003G011082P07LogP6) / ((1 : Rat) - (q11EdgeS003G011082P07LogY ^ 2))))) + ((q11EdgeS003G011082P07LogK : Rat) * L2.lo))) = N3.frac (534979714091) 1099511627776 := root129_rdn_cert (534979714091 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (991686407496219524170944987347218161113286885587860895040257110754010928493688801290517309703113764668826432728350720000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((534979714094 : Int)-1) * 991686407496219524170944987347218161113286885587860895040257110754010928493688801290517309703113764668826432728350720000000000000000000000 < (482516143849938314717677756392090818598182694227938912555495901197851976597598573836035614978096908887969728697070940219276906703678640297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402434873087395624649090497628759970714169461292791424555292844973563981758803774237202343703908612675402962813241103447788280156858089471 rfl
  have hInt119 : (482516143849938314717677756392090818598182694227938912555495901197851976597598573836035614978096908887969728697070940219276906703678640297 : Int) * 1099511627776 ≤ (534979714094 : Int) * 991686407496219524170944987347218161113286885587860895040257110754010928493688801290517309703113764668826432728350720000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 589251534408823899521854489718458190399117424295069470484964265780446946734885027053314965999205151993423469915109616552211719843141910528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P07LogY) * q11EdgeS003G011082P07LogP6) / ((1 : Rat) - (q11EdgeS003G011082P07LogY ^ 2))))) + ((q11EdgeS003G011082P07LogUp - q11EdgeS003G011082P07LogDown) / q11EdgeS003G011082P07LogDown)) + ((q11EdgeS003G011082P07LogK : Rat) * L2.hi))) = N3.frac (534979714094) 1099511627776 := root129_rup_cert (534979714094 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G011082P07LogPositive.lo = N3.frac (534979714091) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G011082P07LogPositive.hi = N3.frac (267489857047) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (534979714091 : Int) * 1099511627776 = (534979714091 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082P07LogY) * q11EdgeS003G011082P07LogP6) / ((1 : Rat) - (q11EdgeS003G011082P07LogY ^ 2))))) + ((q11EdgeS003G011082P07LogK : Rat) * L2.lo))) = q11EdgeS003G011082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (534979714094 : Int) * 549755813888 = (267489857047 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G011082P07LogY * q11EdgeS003G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P07LogY) * q11EdgeS003G011082P07LogP6) / ((1 : Rat) - (q11EdgeS003G011082P07LogY ^ 2))))) + ((q11EdgeS003G011082P07LogUp - q11EdgeS003G011082P07LogDown) / q11EdgeS003G011082P07LogDown)) + ((q11EdgeS003G011082P07LogK : Rat) * L2.hi))) = q11EdgeS003G011082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G011082P07LogValue : QI := ⟨((534979714091 : Rat) / 1099511627776), ((267489857047 : Rat) / 549755813888)⟩
theorem q11EdgeS003G011082P07LogValue_exact : logI q11EdgeS003G011082P07LogArgument = q11EdgeS003G011082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G011082P07LogArgument q11EdgeS003G011082P07LogK q11EdgeS003G011082P07LogPositive q11EdgeS003G011082P07LogValue q11EdgeS003G011082P07LogK_exact q11EdgeS003G011082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P07LogArgument = N3.frac (9929206856435543457857280171744912089) (6103847962795970185407078472781640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6103847962795970185407078472781640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6103847962795970185407078472781640624 rfl
  have hInt7 : (0 : Int) * 6103847962795970185407078472781640625 < (9929206856435543457857280171744912089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9929206856435543457857280171744912088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G011082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082P07LogPositive.lo = N3.frac (534979714091) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G011082P07LogPositive.hi = N3.frac (267489857047) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G011082P07LogValue.lo = N3.frac (534979714091) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G011082P07LogValue.hi = N3.frac (267489857047) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (534979714091 : Int) * 1099511627776 = (534979714091 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G011082P07LogPositive.lo = q11EdgeS003G011082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (267489857047 : Int) * 549755813888 = (267489857047 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G011082P07LogPositive.hi = q11EdgeS003G011082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G011082P07AtanMagnitude : Rat := ((3091194330460641467 : Rat) / 611330080859375000)
def q11EdgeS003G011082P07AtanReduced : Rat := ((611330080859375000 : Rat) / 3091194330460641467)
def q11EdgeS003G011082P07AtanRatio : Rat := ((-645874007023141467 : Rat) / 12976107402701940868)
def q11EdgeS003G011082P07AtanDown : Rat := ((-27363598295 : Rat) / 549755813888)
def q11EdgeS003G011082P07AtanUp : Rat := ((-54727196589 : Rat) / 1099511627776)
def q11EdgeS003G011082P07AtanIndex : Nat := 1
theorem q11EdgeS003G011082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G011082P07AtanArgument = q11EdgeS003G011082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G011082P07AtanArgument = N3.frac (3091194330460641467) (611330080859375000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (611330080859375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 611330080859374999 rfl
  have hInt5 : (0 : Int) * 611330080859375000 ≤ (3091194330460641467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3091194330460641467 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G011082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G011082P07AtanMagnitude = N3.frac (3091194330460641467) (611330080859375000) := rfl
  have hInt8 : (611330080859375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (611330080859375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3091194330460641467 : Int) * 611330080859375000 = (3091194330460641467 : Int) * 611330080859375000 := rfl
  have hBridge11 : q11EdgeS003G011082P07AtanArgument = q11EdgeS003G011082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G011082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G011082P07AtanMagnitude = q11EdgeS003G011082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G011082P07AtanMagnitude = N3.frac (3091194330460641467) (611330080859375000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (611330080859375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 611330080859374999 rfl
  have hInt5 : (1 : Int) * 611330080859375000 < (3091194330460641467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2479864249601266466 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G011082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (611330080859375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3091194330460641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3091194330460641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 611330080859375000 * (3091194330460641467 : Int) = (611330080859375000 : Int) * 1 * (3091194330460641467 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G011082P07AtanMagnitude) = N3.frac (611330080859375000) (3091194330460641467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G011082P07AtanReduced = N3.frac (611330080859375000) (3091194330460641467) := rfl
  have hInt14 : (3091194330460641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3091194330460641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (611330080859375000 : Int) * 3091194330460641467 = (611330080859375000 : Int) * 3091194330460641467 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G011082P07AtanMagnitude) = q11EdgeS003G011082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G011082P07AtanIndex_exact : atIdx q11EdgeS003G011082P07AtanReduced = q11EdgeS003G011082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G011082P07AtanReduced = N3.frac (611330080859375000) (3091194330460641467) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3091194330460641467 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3091194330460641466 rfl
  have hInt12 : (1 : Int) * 3091194330460641467 ≤ (611330080859375000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1799446316414358533 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G011082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3091194330460641467 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3091194330460641466 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (611330080859375000 : Int) * 8 < (3 : Int) * 3091194330460641467 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4382942344506924400 rfl
  have hBridge25 : q11EdgeS003G011082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G011082P07AtanIndex]
theorem q11EdgeS003G011082P07AtanRatio_exact : (q11EdgeS003G011082P07AtanReduced - (q11EdgeS003G011082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G011082P07AtanReduced * ((q11EdgeS003G011082P07AtanIndex : Rat) / 4)) = q11EdgeS003G011082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G011082P07AtanReduced = N3.frac (611330080859375000) (3091194330460641467) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G011082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G011082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G011082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G011082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3091194330460641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12364777321842565868 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((611330080859375000 : Int) * 4 - (1 : Int) * 3091194330460641467) * (12364777321842565868 : Int) = (-645874007023141467 : Int) * 3091194330460641467 * 4 := rfl
  have hBridge16 : (q11EdgeS003G011082P07AtanReduced - ((q11EdgeS003G011082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-645874007023141467) (12364777321842565868) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3091194330460641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3091194330460641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (611330080859375000 : Int) * (1 : Int) * (3091194330460641467 : Int) = (152832520214843750 : Int) * 3091194330460641467 * 4 := rfl
  have hBridge22 : (q11EdgeS003G011082P07AtanReduced * ((q11EdgeS003G011082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (152832520214843750) (3091194330460641467) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3091194330460641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3091194330460641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3091194330460641467 + (152832520214843750 : Int) * 1) * (3091194330460641467 : Int) = (3244026850675485217 : Int) * 1 * 3091194330460641467 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G011082P07AtanReduced * ((q11EdgeS003G011082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3244026850675485217) (3091194330460641467) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12364777321842565868 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3091194330460641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12976107402701940868 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3244026850675485217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-645874007023141467 : Int) * 3091194330460641467 * (12976107402701940868 : Int) = (-645874007023141467 : Int) * 12364777321842565868 * (3244026850675485217 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082P07AtanReduced - ((q11EdgeS003G011082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082P07AtanReduced * ((q11EdgeS003G011082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-645874007023141467) (12976107402701940868) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G011082P07AtanRatio = N3.frac (-645874007023141467) (12976107402701940868) := rfl
  have hInt35 : (12976107402701940868 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12976107402701940868 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-645874007023141467 : Int) * 12976107402701940868 = (-645874007023141467 : Int) * 12976107402701940868 := rfl
  have hBridge38 : ((q11EdgeS003G011082P07AtanReduced - ((q11EdgeS003G011082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082P07AtanReduced * ((q11EdgeS003G011082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G011082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G011082P07AtanDown_exact : rdn q11EdgeS003G011082P07AtanRatio = q11EdgeS003G011082P07AtanDown := by
  have hBridge1 : q11EdgeS003G011082P07AtanRatio = N3.frac (-645874007023141467) (12976107402701940868) := rfl
  have hInt2 : 0 < (12976107402701940868 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-54727196590 : Int) * 12976107402701940868 ≤ (-645874007023141467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 401484575296652728 rfl
  have hInt4 : (-645874007023141467 : Int) * 1099511627776 < ((-54727196590 : Int)+1) * 12976107402701940868 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12574622827405288139 rfl
  have hBridge5 : (rdn q11EdgeS003G011082P07AtanRatio) = N3.frac (-54727196590) 1099511627776 := root129_rdn_cert (-54727196590 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082P07AtanDown = N3.frac (-27363598295) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-54727196590 : Int) * 549755813888 = (-27363598295 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G011082P07AtanRatio) = q11EdgeS003G011082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G011082P07AtanUp_exact : rup q11EdgeS003G011082P07AtanRatio = q11EdgeS003G011082P07AtanUp := by
  have hBridge1 : q11EdgeS003G011082P07AtanRatio = N3.frac (-645874007023141467) (12976107402701940868) := rfl
  have hInt2 : 0 < (12976107402701940868 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-54727196589 : Int)-1) * 12976107402701940868 < (-645874007023141467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401484575296652727 rfl
  have hInt4 : (-645874007023141467 : Int) * 1099511627776 ≤ (-54727196589 : Int) * 12976107402701940868 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12574622827405288140 rfl
  have hBridge5 : (rup q11EdgeS003G011082P07AtanRatio) = N3.frac (-54727196589) 1099511627776 := root129_rup_cert (-54727196589 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082P07AtanUp = N3.frac (-54727196589) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-54727196589 : Int) * 1099511627776 = (-54727196589 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G011082P07AtanRatio) = q11EdgeS003G011082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G011082P07AtanH0 : Rat := ((158737886524921608561850945909621667250435298019422842376557319468318926508838579822954753067109682574105300687774005587 : Rat) / (63 * 2 ^ 390))
def q11EdgeS003G011082P07AtanH1 : Rat := ((174957689617059970844722539464865931376588946392770651567059765412421255011595808710668830860381 : Rat) / (63 * 2 ^ 312))
def q11EdgeS003G011082P07AtanH2 : Rat := ((1736168213200432635531300225372752132837471429273107008597672569673163967 : Rat) / (315 * 2 ^ 234))
def q11EdgeS003G011082P07AtanH3 : Rat := ((820513776456075633426479014741394772998486812349 : Rat) / (63 * 2 ^ 156))
def q11EdgeS003G011082P07AtanH4 : Rat := ((301618827757761735298069 : Rat) / (9 * 2 ^ 78))
def q11EdgeS003G011082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082P07AtanP1 : Rat := ((748766511650126907025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G011082P07AtanP2 : Rat := ((560651288968699633183326274787892994350625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G011082P07AtanP3 : Rat := ((419796909893240500962459232705285868250528302253212629625640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G011082P07AtanP4 : Rat := ((314329867822264338997097811497659147423895975679049072192031632189293998165437890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G011082P07AtanP5 : Rat := ((235359678636722341983443954584977215124194852278538416826579444633414420445763466496173019461771494140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G011082P07AtanP6 : Rat := ((176229445555913484393182414416046564334805615623552461101974537541583699764225327669041990872624918688869356322332441650390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G011082P07AtanH6_exact : hsum (-q11EdgeS003G011082P07AtanDown ^ 2) 6 0 = q11EdgeS003G011082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G011082P07AtanDown = N3.frac (-27363598295) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27363598295 : Int) * (-27363598295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (748766511650126907025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P07AtanDown ^ 2) = (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) := pow_two q11EdgeS003G011082P07AtanDown
  have hBridge8 : (q11EdgeS003G011082P07AtanDown ^ 2) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P07AtanDown ^ 2)) = N3.frac (-748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G011082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G011082P07AtanH5_exact : hsum (-q11EdgeS003G011082P07AtanDown ^ 2) 5 1 = q11EdgeS003G011082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G011082P07AtanDown = N3.frac (-27363598295) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27363598295 : Int) * (-27363598295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (748766511650126907025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P07AtanDown ^ 2) = (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) := pow_two q11EdgeS003G011082P07AtanDown
  have hBridge8 : (q11EdgeS003G011082P07AtanDown ^ 2) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P07AtanDown ^ 2)) = N3.frac (-748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-748766511650126907025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P07AtanDown ^ 2)) * q11EdgeS003G011082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082P07AtanDown ^ 2)) * q11EdgeS003G011082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082P07AtanDown ^ 2)) * q11EdgeS003G011082P07AtanH6)) = q11EdgeS003G011082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P07AtanDown ^ 2) 5 0 q11EdgeS003G011082P07AtanH6 q11EdgeS003G011082P07AtanH5 q11EdgeS003G011082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3a69400cdcc787f1 : q11EdgeS003G011082P07AtanH4 = N3.frac (301618827757761735298069) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G011082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P07AtanH4_exact : hsum (-q11EdgeS003G011082P07AtanDown ^ 2) 4 2 = q11EdgeS003G011082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G011082P07AtanDown = N3.frac (-27363598295) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27363598295 : Int) * (-27363598295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (748766511650126907025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P07AtanDown ^ 2) = (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) := pow_two q11EdgeS003G011082P07AtanDown
  have hBridge8 : (q11EdgeS003G011082P07AtanDown ^ 2) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P07AtanDown ^ 2)) = N3.frac (-748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P07AtanH4 = N3.frac (301618827757761735298069) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3a69400cdcc787f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-748766511650126907025 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-68069682877284264275 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P07AtanDown ^ 2)) * q11EdgeS003G011082P07AtanH5) = N3.frac (-68069682877284264275) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-68069682877284264275 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301618827757761735298069 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082P07AtanDown ^ 2)) * q11EdgeS003G011082P07AtanH5)) = N3.frac (301618827757761735298069) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301618827757761735298069 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301618827757761735298069 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082P07AtanDown ^ 2)) * q11EdgeS003G011082P07AtanH5)) = q11EdgeS003G011082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P07AtanDown ^ 2) 4 1 q11EdgeS003G011082P07AtanH5 q11EdgeS003G011082P07AtanH4 q11EdgeS003G011082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7107163448cfbb19 : q11EdgeS003G011082P07AtanH3 = N3.frac (820513776456075633426479014741394772998486812349) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G011082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P07AtanH3_exact : hsum (-q11EdgeS003G011082P07AtanDown ^ 2) 3 3 = q11EdgeS003G011082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G011082P07AtanDown = N3.frac (-27363598295) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27363598295 : Int) * (-27363598295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (748766511650126907025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P07AtanDown ^ 2) = (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) := pow_two q11EdgeS003G011082P07AtanDown
  have hBridge8 : (q11EdgeS003G011082P07AtanDown ^ 2) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P07AtanDown ^ 2)) = N3.frac (-748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P07AtanH3 = N3.frac (820513776456075633426479014741394772998486812349) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7107163448cfbb19
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P07AtanH4 = N3.frac (301618827757761735298069) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3a69400cdcc787f1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-748766511650126907025 : Int) * (301618827757761735298069 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-225842077508179723299100523073489365425034725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P07AtanDown ^ 2)) * q11EdgeS003G011082P07AtanH4) = N3.frac (-225842077508179723299100523073489365425034725) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-225842077508179723299100523073489365425034725 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (820513776456075633426479014741394772998486812349 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082P07AtanDown ^ 2)) * q11EdgeS003G011082P07AtanH4)) = N3.frac (820513776456075633426479014741394772998486812349) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (820513776456075633426479014741394772998486812349 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (820513776456075633426479014741394772998486812349 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082P07AtanDown ^ 2)) * q11EdgeS003G011082P07AtanH4)) = q11EdgeS003G011082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P07AtanDown ^ 2) 3 2 q11EdgeS003G011082P07AtanH4 q11EdgeS003G011082P07AtanH3 q11EdgeS003G011082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6d4d92e1c26ab345 : q11EdgeS003G011082P07AtanH2 = N3.frac (1736168213200432635531300225372752132837471429273107008597672569673163967) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G011082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P07AtanH2_exact : hsum (-q11EdgeS003G011082P07AtanDown ^ 2) 2 4 = q11EdgeS003G011082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G011082P07AtanDown = N3.frac (-27363598295) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27363598295 : Int) * (-27363598295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (748766511650126907025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P07AtanDown ^ 2) = (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) := pow_two q11EdgeS003G011082P07AtanDown
  have hBridge8 : (q11EdgeS003G011082P07AtanDown ^ 2) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P07AtanDown ^ 2)) = N3.frac (-748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P07AtanH2 = N3.frac (1736168213200432635531300225372752132837471429273107008597672569673163967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6d4d92e1c26ab345
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P07AtanH3 = N3.frac (820513776456075633426479014741394772998486812349) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7107163448cfbb19
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-748766511650126907025 : Int) * (820513776456075633426479014741394772998486812349 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-614373238157887780451650384211656236041606342766080660656706944851725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P07AtanDown ^ 2)) * q11EdgeS003G011082P07AtanH3) = N3.frac (-614373238157887780451650384211656236041606342766080660656706944851725) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-614373238157887780451650384211656236041606342766080660656706944851725 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1736168213200432635531300225372752132837471429273107008597672569673163967 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082P07AtanDown ^ 2)) * q11EdgeS003G011082P07AtanH3)) = N3.frac (1736168213200432635531300225372752132837471429273107008597672569673163967) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1736168213200432635531300225372752132837471429273107008597672569673163967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1736168213200432635531300225372752132837471429273107008597672569673163967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082P07AtanDown ^ 2)) * q11EdgeS003G011082P07AtanH3)) = q11EdgeS003G011082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P07AtanDown ^ 2) 2 3 q11EdgeS003G011082P07AtanH3 q11EdgeS003G011082P07AtanH2 q11EdgeS003G011082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2807714fcdf1a087 : q11EdgeS003G011082P07AtanH1 = N3.frac (174957689617059970844722539464865931376588946392770651567059765412421255011595808710668830860381) (((63 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G011082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P07AtanH1_exact : hsum (-q11EdgeS003G011082P07AtanDown ^ 2) 1 5 = q11EdgeS003G011082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G011082P07AtanDown = N3.frac (-27363598295) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27363598295 : Int) * (-27363598295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (748766511650126907025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P07AtanDown ^ 2) = (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) := pow_two q11EdgeS003G011082P07AtanDown
  have hBridge8 : (q11EdgeS003G011082P07AtanDown ^ 2) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P07AtanDown ^ 2)) = N3.frac (-748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P07AtanH1 = N3.frac (174957689617059970844722539464865931376588946392770651567059765412421255011595808710668830860381) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2807714fcdf1a087
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P07AtanH2 = N3.frac (1736168213200432635531300225372752132837471429273107008597672569673163967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6d4d92e1c26ab345
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-748766511650126907025 : Int) * (1736168213200432635531300225372752132837471429273107008597672569673163967 : Int) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (-259996923327184351744084869355140524414158956798520967658491479245206868847361408402277833635 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P07AtanDown ^ 2)) * q11EdgeS003G011082P07AtanH2) = N3.frac (-259996923327184351744084869355140524414158956798520967658491479245206868847361408402277833635) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 312 : Nat) : Int) + (-259996923327184351744084869355140524414158956798520967658491479245206868847361408402277833635 : Int) * 3) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (174957689617059970844722539464865931376588946392770651567059765412421255011595808710668830860381 : Int) * 3 * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082P07AtanDown ^ 2)) * q11EdgeS003G011082P07AtanH2)) = N3.frac (174957689617059970844722539464865931376588946392770651567059765412421255011595808710668830860381) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (174957689617059970844722539464865931376588946392770651567059765412421255011595808710668830860381 : Int) * ((63 * 2 ^ 312 : Nat) : Int) = (174957689617059970844722539464865931376588946392770651567059765412421255011595808710668830860381 : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082P07AtanDown ^ 2)) * q11EdgeS003G011082P07AtanH2)) = q11EdgeS003G011082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P07AtanDown ^ 2) 1 4 q11EdgeS003G011082P07AtanH2 q11EdgeS003G011082P07AtanH1 q11EdgeS003G011082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cffc4e6dc114ad31 : q11EdgeS003G011082P07AtanH0 = N3.frac (158737886524921608561850945909621667250435298019422842376557319468318926508838579822954753067109682574105300687774005587) (((63 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G011082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P07AtanH0_exact : hsum (-q11EdgeS003G011082P07AtanDown ^ 2) 0 6 = q11EdgeS003G011082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G011082P07AtanDown = N3.frac (-27363598295) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27363598295 : Int) * (-27363598295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (748766511650126907025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P07AtanDown ^ 2) = (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) := pow_two q11EdgeS003G011082P07AtanDown
  have hBridge8 : (q11EdgeS003G011082P07AtanDown ^ 2) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P07AtanDown ^ 2)) = N3.frac (-748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P07AtanH0 = N3.frac (158737886524921608561850945909621667250435298019422842376557319468318926508838579822954753067109682574105300687774005587) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cffc4e6dc114ad31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P07AtanH1 = N3.frac (174957689617059970844722539464865931376588946392770651567059765412421255011595808710668830860381) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2807714fcdf1a087
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-748766511650126907025 : Int) * (174957689617059970844722539464865931376588946392770651567059765412421255011595808710668830860381 : Int) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (-131002458940931622058143774157383611646210719093838588610199537599823673838173362267568472586297289627023369143076525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P07AtanDown ^ 2)) * q11EdgeS003G011082P07AtanH1) = N3.frac (-131002458940931622058143774157383611646210719093838588610199537599823673838173362267568472586297289627023369143076525) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 390 : Nat) : Int) + (-131002458940931622058143774157383611646210719093838588610199537599823673838173362267568472586297289627023369143076525 : Int) * 1) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (158737886524921608561850945909621667250435298019422842376557319468318926508838579822954753067109682574105300687774005587 : Int) * 1 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082P07AtanDown ^ 2)) * q11EdgeS003G011082P07AtanH1)) = N3.frac (158737886524921608561850945909621667250435298019422842376557319468318926508838579822954753067109682574105300687774005587) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (158737886524921608561850945909621667250435298019422842376557319468318926508838579822954753067109682574105300687774005587 : Int) * ((63 * 2 ^ 390 : Nat) : Int) = (158737886524921608561850945909621667250435298019422842376557319468318926508838579822954753067109682574105300687774005587 : Int) * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082P07AtanDown ^ 2)) * q11EdgeS003G011082P07AtanH1)) = q11EdgeS003G011082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P07AtanDown ^ 2) 0 5 q11EdgeS003G011082P07AtanH1 q11EdgeS003G011082P07AtanH0 q11EdgeS003G011082P07AtanH1_exact hBridge33
theorem q11EdgeS003G011082P07AtanP0_exact : (q11EdgeS003G011082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G011082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G011082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_75e93b13f544bbe4 : q11EdgeS003G011082P07AtanP1 = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G011082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P07AtanP1_exact : (q11EdgeS003G011082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G011082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G011082P07AtanP1 = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_75e93b13f544bbe4
  have hBridge2 : q11EdgeS003G011082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082P07AtanDown = N3.frac (-27363598295) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27363598295 : Int) * (-27363598295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (748766511650126907025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P07AtanDown ^ 2) = (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) := pow_two q11EdgeS003G011082P07AtanDown
  have hBridge10 : (q11EdgeS003G011082P07AtanDown ^ 2) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (748766511650126907025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (748766511650126907025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P07AtanP0 * (q11EdgeS003G011082P07AtanDown ^ 2)) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (748766511650126907025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (748766511650126907025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P07AtanP0 * (q11EdgeS003G011082P07AtanDown ^ 2)) = q11EdgeS003G011082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P07AtanDown ^ 2) 0 q11EdgeS003G011082P07AtanP0 q11EdgeS003G011082P07AtanP1 q11EdgeS003G011082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1c6f3946109dd2d1 : q11EdgeS003G011082P07AtanP2 = N3.frac (560651288968699633183326274787892994350625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G011082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P07AtanP2_exact : (q11EdgeS003G011082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G011082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G011082P07AtanP2 = N3.frac (560651288968699633183326274787892994350625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1c6f3946109dd2d1
  have hBridge2 : q11EdgeS003G011082P07AtanP1 = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_75e93b13f544bbe4
  have hBridge3 : q11EdgeS003G011082P07AtanDown = N3.frac (-27363598295) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27363598295 : Int) * (-27363598295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (748766511650126907025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P07AtanDown ^ 2) = (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) := pow_two q11EdgeS003G011082P07AtanDown
  have hBridge10 : (q11EdgeS003G011082P07AtanDown ^ 2) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (748766511650126907025 : Int) * (748766511650126907025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (560651288968699633183326274787892994350625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P07AtanP1 * (q11EdgeS003G011082P07AtanDown ^ 2)) = N3.frac (560651288968699633183326274787892994350625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (560651288968699633183326274787892994350625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (560651288968699633183326274787892994350625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P07AtanP1 * (q11EdgeS003G011082P07AtanDown ^ 2)) = q11EdgeS003G011082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P07AtanDown ^ 2) 1 q11EdgeS003G011082P07AtanP1 q11EdgeS003G011082P07AtanP2 q11EdgeS003G011082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_91a3f8dee3595a23 : q11EdgeS003G011082P07AtanP3 = N3.frac (419796909893240500962459232705285868250528302253212629625640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G011082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P07AtanP3_exact : (q11EdgeS003G011082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G011082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G011082P07AtanP3 = N3.frac (419796909893240500962459232705285868250528302253212629625640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_91a3f8dee3595a23
  have hBridge2 : q11EdgeS003G011082P07AtanP2 = N3.frac (560651288968699633183326274787892994350625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1c6f3946109dd2d1
  have hBridge3 : q11EdgeS003G011082P07AtanDown = N3.frac (-27363598295) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27363598295 : Int) * (-27363598295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (748766511650126907025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P07AtanDown ^ 2) = (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) := pow_two q11EdgeS003G011082P07AtanDown
  have hBridge10 : (q11EdgeS003G011082P07AtanDown ^ 2) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (560651288968699633183326274787892994350625 : Int) * (748766511650126907025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (419796909893240500962459232705285868250528302253212629625640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P07AtanP2 * (q11EdgeS003G011082P07AtanDown ^ 2)) = N3.frac (419796909893240500962459232705285868250528302253212629625640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (419796909893240500962459232705285868250528302253212629625640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (419796909893240500962459232705285868250528302253212629625640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P07AtanP2 * (q11EdgeS003G011082P07AtanDown ^ 2)) = q11EdgeS003G011082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P07AtanDown ^ 2) 2 q11EdgeS003G011082P07AtanP2 q11EdgeS003G011082P07AtanP3 q11EdgeS003G011082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d6c5fc9ca79f1ea0 : q11EdgeS003G011082P07AtanP4 = N3.frac (314329867822264338997097811497659147423895975679049072192031632189293998165437890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G011082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P07AtanP4_exact : (q11EdgeS003G011082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G011082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G011082P07AtanP4 = N3.frac (314329867822264338997097811497659147423895975679049072192031632189293998165437890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d6c5fc9ca79f1ea0
  have hBridge2 : q11EdgeS003G011082P07AtanP3 = N3.frac (419796909893240500962459232705285868250528302253212629625640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_91a3f8dee3595a23
  have hBridge3 : q11EdgeS003G011082P07AtanDown = N3.frac (-27363598295) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27363598295 : Int) * (-27363598295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (748766511650126907025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P07AtanDown ^ 2) = (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) := pow_two q11EdgeS003G011082P07AtanDown
  have hBridge10 : (q11EdgeS003G011082P07AtanDown ^ 2) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (419796909893240500962459232705285868250528302253212629625640625 : Int) * (748766511650126907025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (314329867822264338997097811497659147423895975679049072192031632189293998165437890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P07AtanP3 * (q11EdgeS003G011082P07AtanDown ^ 2)) = N3.frac (314329867822264338997097811497659147423895975679049072192031632189293998165437890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (314329867822264338997097811497659147423895975679049072192031632189293998165437890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (314329867822264338997097811497659147423895975679049072192031632189293998165437890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P07AtanP3 * (q11EdgeS003G011082P07AtanDown ^ 2)) = q11EdgeS003G011082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P07AtanDown ^ 2) 3 q11EdgeS003G011082P07AtanP3 q11EdgeS003G011082P07AtanP4 q11EdgeS003G011082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d1d7eadf54c8f89b : q11EdgeS003G011082P07AtanP5 = N3.frac (235359678636722341983443954584977215124194852278538416826579444633414420445763466496173019461771494140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G011082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P07AtanP5_exact : (q11EdgeS003G011082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G011082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G011082P07AtanP5 = N3.frac (235359678636722341983443954584977215124194852278538416826579444633414420445763466496173019461771494140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d1d7eadf54c8f89b
  have hBridge2 : q11EdgeS003G011082P07AtanP4 = N3.frac (314329867822264338997097811497659147423895975679049072192031632189293998165437890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d6c5fc9ca79f1ea0
  have hBridge3 : q11EdgeS003G011082P07AtanDown = N3.frac (-27363598295) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27363598295 : Int) * (-27363598295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (748766511650126907025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P07AtanDown ^ 2) = (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) := pow_two q11EdgeS003G011082P07AtanDown
  have hBridge10 : (q11EdgeS003G011082P07AtanDown ^ 2) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (314329867822264338997097811497659147423895975679049072192031632189293998165437890625 : Int) * (748766511650126907025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (235359678636722341983443954584977215124194852278538416826579444633414420445763466496173019461771494140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P07AtanP4 * (q11EdgeS003G011082P07AtanDown ^ 2)) = N3.frac (235359678636722341983443954584977215124194852278538416826579444633414420445763466496173019461771494140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (235359678636722341983443954584977215124194852278538416826579444633414420445763466496173019461771494140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (235359678636722341983443954584977215124194852278538416826579444633414420445763466496173019461771494140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P07AtanP4 * (q11EdgeS003G011082P07AtanDown ^ 2)) = q11EdgeS003G011082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P07AtanDown ^ 2) 4 q11EdgeS003G011082P07AtanP4 q11EdgeS003G011082P07AtanP5 q11EdgeS003G011082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4fa9b1ab2373bdc5 : q11EdgeS003G011082P07AtanP6 = N3.frac (176229445555913484393182414416046564334805615623552461101974537541583699764225327669041990872624918688869356322332441650390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G011082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P07AtanP6_exact : (q11EdgeS003G011082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G011082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G011082P07AtanP6 = N3.frac (176229445555913484393182414416046564334805615623552461101974537541583699764225327669041990872624918688869356322332441650390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4fa9b1ab2373bdc5
  have hBridge2 : q11EdgeS003G011082P07AtanP5 = N3.frac (235359678636722341983443954584977215124194852278538416826579444633414420445763466496173019461771494140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d1d7eadf54c8f89b
  have hBridge3 : q11EdgeS003G011082P07AtanDown = N3.frac (-27363598295) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27363598295 : Int) * (-27363598295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (748766511650126907025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P07AtanDown ^ 2) = (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanDown) := pow_two q11EdgeS003G011082P07AtanDown
  have hBridge10 : (q11EdgeS003G011082P07AtanDown ^ 2) = N3.frac (748766511650126907025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (235359678636722341983443954584977215124194852278538416826579444633414420445763466496173019461771494140625 : Int) * (748766511650126907025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (176229445555913484393182414416046564334805615623552461101974537541583699764225327669041990872624918688869356322332441650390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P07AtanP5 * (q11EdgeS003G011082P07AtanDown ^ 2)) = N3.frac (176229445555913484393182414416046564334805615623552461101974537541583699764225327669041990872624918688869356322332441650390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176229445555913484393182414416046564334805615623552461101974537541583699764225327669041990872624918688869356322332441650390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (176229445555913484393182414416046564334805615623552461101974537541583699764225327669041990872624918688869356322332441650390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P07AtanP5 * (q11EdgeS003G011082P07AtanDown ^ 2)) = q11EdgeS003G011082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P07AtanDown ^ 2) 5 q11EdgeS003G011082P07AtanP5 q11EdgeS003G011082P07AtanP6 q11EdgeS003G011082P07AtanP5_exact hBridge19
def q11EdgeS003G011082P07AtanSeries : QI := ⟨((-17066199339333617047705303743022892842666331793007619568354980311065579349820891687249842826010959315927405949836934439747542682124009549953304995071730505 : Rat) / (819 * 2 ^ 507)), ((-17066199339021517799631679970147536447154909642553707446938486745535650133161485264777138016446355820779644114834240702480934179470886719038417465083223223 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS003G011082P07AtanShifted : QI := ⟨((31947955805558733771963091256477019483187935970795569414595983831153588957721082101989783426654024164248973453131408722485553853197637320488913783248999802826310827253027 : Rat) / (390529632568359375 * 2 ^ 507)), ((31947955805707554290819109294887822841526228834188196115029163497420746680519253728974004220308462746203361010943199239563711282126987022200074470154357066891639936639709 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS003G011082P07AtanPositive : QI := ⟨((225080774867904139268007335882950849665236830624395861034826375461570477065315947494044083800153710454776273510517350902595259947672951891674922999423667437541564517063971 : Rat) / (390529632568359375 * 2 ^ 507)), ((225080774868052959787681501781428468267575612489772680760670147729067270427331286977006922019118033210451790891820021395474984818710599841114522691795052575419966155776733 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS003G011082P07AtanValue : QI := ⟨((1512434006341 : Rat) / 1099511627776), ((1512434006343 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2c64ccbba8d8fa91 : q11EdgeS003G011082P07AtanSeries.lo = N3.frac (-17066199339333617047705303743022892842666331793007619568354980311065579349820891687249842826010959315927405949836934439747542682124009549953304995071730505) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b385b0f06f93336 : q11EdgeS003G011082P07AtanSeries.hi = N3.frac (-17066199339021517799631679970147536447154909642553707446938486745535650133161485264777138016446355820779644114834240702480934179470886719038417465083223223) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P07AtanSeries_exact : atser q11EdgeS003G011082P07AtanRatio = q11EdgeS003G011082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G011082P07AtanRatio q11EdgeS003G011082P07AtanDown q11EdgeS003G011082P07AtanUp q11EdgeS003G011082P07AtanH0 q11EdgeS003G011082P07AtanP6 q11EdgeS003G011082P07AtanSeries
    q11EdgeS003G011082P07AtanDown_exact q11EdgeS003G011082P07AtanUp_exact q11EdgeS003G011082P07AtanH0_exact q11EdgeS003G011082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P07AtanDown = N3.frac (-27363598295) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G011082P07AtanUp = N3.frac (-54727196589) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G011082P07AtanH0 = N3.frac (158737886524921608561850945909621667250435298019422842376557319468318926508838579822954753067109682574105300687774005587) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cffc4e6dc114ad31
  have hBridge7 : q11EdgeS003G011082P07AtanP6 = N3.frac (176229445555913484393182414416046564334805615623552461101974537541583699764225327669041990872624918688869356322332441650390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4fa9b1ab2373bdc5
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-27363598295 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27363598294 rfl
  have hBridge11 : q11EdgeS003G011082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (-27363598295 : Int) * (158737886524921608561850945909621667250435298019422842376557319468318926508838579822954753067109682574105300687774005587 : Int) * (((63 * 2 ^ 429 : Nat) : Int) : Int) = (-4343639761065248403051721945536660678069068658892095766539217614973062083933485665273626082889308530662779017050435106625753674165 : Int) * 549755813888 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanH0) = N3.frac (-4343639761065248403051721945536660678069068658892095766539217614973062083933485665273626082889308530662779017050435106625753674165) (((63 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G011082P07AtanDown) = N3.frac (27363598295) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-27363598295) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (27363598295 : Int) * (176229445555913484393182414416046564334805615623552461101974537541583699764225327669041990872624918688869356322332441650390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4822271755942589548708795424738915188472494752833065486453044276606293218468148078200413745725564787209259154139523470767815892333984375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G011082P07AtanDown) * q11EdgeS003G011082P07AtanP6) = N3.frac (4822271755942589548708795424738915188472494752833065486453044276606293218468148078200413745725564787209259154139523470767815892333984375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4822271755942589548708795424738915188472494752833065486453044276606293218468148078200413745725564787209259154139523470767815892333984375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4822271755942589548708795424738915188472494752833065486453044276606293218468148078200413745725564787209259154139523470767815892333984375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G011082P07AtanDown) * q11EdgeS003G011082P07AtanP6) / (13 : Rat)) = N3.frac (4822271755942589548708795424738915188472494752833065486453044276606293218468148078200413745725564787209259154139523470767815892333984375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt33 : ((-4343639761065248403051721945536660678069068658892095766539217614973062083933485665273626082889308530662779017050435106625753674165 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4822271755942589548708795424738915188472494752833065486453044276606293218468148078200413745725564787209259154139523470767815892333984375 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (-17066199339333617047705303743022892842666331793007619568354980311065579349820891687249842826010959315927405949836934439747542682124009549953304995071730505 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanH0) - (((-q11EdgeS003G011082P07AtanDown) * q11EdgeS003G011082P07AtanP6) / (13 : Rat))) = N3.frac (-17066199339333617047705303743022892842666331793007619568354980311065579349820891687249842826010959315927405949836934439747542682124009549953304995071730505) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt38 : ((-4343639761065248403051721945536660678069068658892095766539217614973062083933485665273626082889308530662779017050435106625753674165 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4822271755942589548708795424738915188472494752833065486453044276606293218468148078200413745725564787209259154139523470767815892333984375 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (-17066199339333616440099062494256609705358108275904305820820641454099328056737312834856897299024301462675273988415771251380889260544052233208502560989699255 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanH0) + (((-q11EdgeS003G011082P07AtanDown) * q11EdgeS003G011082P07AtanP6) / (13 : Rat))) = N3.frac (-17066199339333616440099062494256609705358108275904305820820641454099328056737312834856897299024301462675273988415771251380889260544052233208502560989699255) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-54727196589 : Int) * 549755813888 - (-27363598295 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G011082P07AtanUp - q11EdgeS003G011082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt48 : ((-17066199339333616440099062494256609705358108275904305820820641454099328056737312834856897299024301462675273988415771251380889260544052233208502560989699255 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 507 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (-17066199339021517799631679970147536447154909642553707446938486745535650133161485264777138016446355820779644114834240702480934179470886719038417465083223223 : Int) * ((819 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanH0) + (((-q11EdgeS003G011082P07AtanDown) * q11EdgeS003G011082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G011082P07AtanUp - q11EdgeS003G011082P07AtanDown)) = N3.frac (-17066199339021517799631679970147536447154909642553707446938486745535650133161485264777138016446355820779644114834240702480934179470886719038417465083223223) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G011082P07AtanSeries.lo = N3.frac (-17066199339333617047705303743022892842666331793007619568354980311065579349820891687249842826010959315927405949836934439747542682124009549953304995071730505) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c64ccbba8d8fa91
  have hBridge53 : q11EdgeS003G011082P07AtanSeries.hi = N3.frac (-17066199339021517799631679970147536447154909642553707446938486745535650133161485264777138016446355820779644114834240702480934179470886719038417465083223223) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b385b0f06f93336
  have hInt54 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt56 : (-17066199339333617047705303743022892842666331793007619568354980311065579349820891687249842826010959315927405949836934439747542682124009549953304995071730505 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (-17066199339333617047705303743022892842666331793007619568354980311065579349820891687249842826010959315927405949836934439747542682124009549953304995071730505 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanH0) - (((-q11EdgeS003G011082P07AtanDown) * q11EdgeS003G011082P07AtanP6) / (13 : Rat))) = q11EdgeS003G011082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt60 : (-17066199339021517799631679970147536447154909642553707446938486745535650133161485264777138016446355820779644114834240702480934179470886719038417465083223223 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (-17066199339021517799631679970147536447154909642553707446938486745535650133161485264777138016446355820779644114834240702480934179470886719038417465083223223 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G011082P07AtanDown * q11EdgeS003G011082P07AtanH0) + (((-q11EdgeS003G011082P07AtanDown) * q11EdgeS003G011082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G011082P07AtanUp - q11EdgeS003G011082P07AtanDown)) = q11EdgeS003G011082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d7cd3eebc10d275b : q11EdgeS003G011082P07AtanShifted.lo = N3.frac (31947955805558733771963091256477019483187935970795569414595983831153588957721082101989783426654024164248973453131408722485553853197637320488913783248999802826310827253027) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8eafabbed4af3f0d : q11EdgeS003G011082P07AtanShifted.hi = N3.frac (31947955805707554290819109294887822841526228834188196115029163497420746680519253728974004220308462746203361010943199239563711282126987022200074470154357066891639936639709) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P07AtanShifted_exact : atanS q11EdgeS003G011082P07AtanReduced = q11EdgeS003G011082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G011082P07AtanReduced q11EdgeS003G011082P07AtanRatio q11EdgeS003G011082P07AtanIndex q11EdgeS003G011082P07AtanSeries q11EdgeS003G011082P07AtanShifted
    q11EdgeS003G011082P07AtanIndex_exact q11EdgeS003G011082P07AtanRatio_exact q11EdgeS003G011082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G011082P07AtanSeries.lo = N3.frac (-17066199339333617047705303743022892842666331793007619568354980311065579349820891687249842826010959315927405949836934439747542682124009549953304995071730505) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c64ccbba8d8fa91
  have hBridge9 : q11EdgeS003G011082P07AtanSeries.hi = N3.frac (-17066199339021517799631679970147536447154909642553707446938486745535650133161485264777138016446355820779644114834240702480934179470886719038417465083223223) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b385b0f06f93336
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt12 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (-17066199339333617047705303743022892842666331793007619568354980311065579349820891687249842826010959315927405949836934439747542682124009549953304995071730505 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (31947955805558733771963091256477019483187935970795569414595983831153588957721082101989783426654024164248973453131408722485553853197637320488913783248999802826310827253027 : Int) * 1000000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G011082P07AtanSeries.lo) = N3.frac (31947955805558733771963091256477019483187935970795569414595983831153588957721082101989783426654024164248973453131408722485553853197637320488913783248999802826310827253027) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt17 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (-17066199339021517799631679970147536447154909642553707446938486745535650133161485264777138016446355820779644114834240702480934179470886719038417465083223223 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (31947955805707554290819109294887822841526228834188196115029163497420746680519253728974004220308462746203361010943199239563711282126987022200074470154357066891639936639709 : Int) * 1000000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G011082P07AtanSeries.hi) = N3.frac (31947955805707554290819109294887822841526228834188196115029163497420746680519253728974004220308462746203361010943199239563711282126987022200074470154357066891639936639709) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G011082P07AtanShifted.lo = N3.frac (31947955805558733771963091256477019483187935970795569414595983831153588957721082101989783426654024164248973453131408722485553853197637320488913783248999802826310827253027) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7cd3eebc10d275b
  have hBridge21 : q11EdgeS003G011082P07AtanShifted.hi = N3.frac (31947955805707554290819109294887822841526228834188196115029163497420746680519253728974004220308462746203361010943199239563711282126987022200074470154357066891639936639709) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8eafabbed4af3f0d
  have hInt22 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (31947955805558733771963091256477019483187935970795569414595983831153588957721082101989783426654024164248973453131408722485553853197637320488913783248999802826310827253027 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (31947955805558733771963091256477019483187935970795569414595983831153588957721082101989783426654024164248973453131408722485553853197637320488913783248999802826310827253027 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G011082P07AtanSeries.lo) = q11EdgeS003G011082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (31947955805707554290819109294887822841526228834188196115029163497420746680519253728974004220308462746203361010943199239563711282126987022200074470154357066891639936639709 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (31947955805707554290819109294887822841526228834188196115029163497420746680519253728974004220308462746203361010943199239563711282126987022200074470154357066891639936639709 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G011082P07AtanSeries.hi) = q11EdgeS003G011082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G011082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_59d973d0ab506b5e : q11EdgeS003G011082P07AtanPositive.lo = N3.frac (225080774867904139268007335882950849665236830624395861034826375461570477065315947494044083800153710454776273510517350902595259947672951891674922999423667437541564517063971) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19cf5b93384df689 : q11EdgeS003G011082P07AtanPositive.hi = N3.frac (225080774868052959787681501781428468267575612489772680760670147729067270427331286977006922019118033210451790891820021395474984818710599841114522691795052575419966155776733) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P07AtanPositive_exact : atanP q11EdgeS003G011082P07AtanMagnitude = q11EdgeS003G011082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G011082P07AtanMagnitude q11EdgeS003G011082P07AtanReduced q11EdgeS003G011082P07AtanShifted q11EdgeS003G011082P07AtanPositive
    q11EdgeS003G011082P07AtanReduced_exact q11EdgeS003G011082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P07AtanMagnitude = N3.frac (3091194330460641467) (611330080859375000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (611330080859375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 611330080859374999 rfl
  have hInt7 : (1 : Int) * 611330080859375000 < (3091194330460641467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2479864249601266466 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G011082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G011082P07AtanShifted.lo = N3.frac (31947955805558733771963091256477019483187935970795569414595983831153588957721082101989783426654024164248973453131408722485553853197637320488913783248999802826310827253027) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7cd3eebc10d275b
  have hBridge24 : q11EdgeS003G011082P07AtanShifted.hi = N3.frac (31947955805707554290819109294887822841526228834188196115029163497420746680519253728974004220308462746203361010943199239563711282126987022200074470154357066891639936639709) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8eafabbed4af3f0d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (31947955805707554290819109294887822841526228834188196115029163497420746680519253728974004220308462746203361010943199239563711282126987022200074470154357066891639936639709 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (225080774867904139268007335882950849665236830624395861034826375461570477065315947494044083800153710454776273510517350902595259947672951891674922999423667437541564517063971 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082P07AtanShifted.hi) = N3.frac (225080774867904139268007335882950849665236830624395861034826375461570477065315947494044083800153710454776273510517350902595259947672951891674922999423667437541564517063971) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (31947955805558733771963091256477019483187935970795569414595983831153588957721082101989783426654024164248973453131408722485553853197637320488913783248999802826310827253027 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (225080774868052959787681501781428468267575612489772680760670147729067270427331286977006922019118033210451790891820021395474984818710599841114522691795052575419966155776733 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082P07AtanShifted.lo) = N3.frac (225080774868052959787681501781428468267575612489772680760670147729067270427331286977006922019118033210451790891820021395474984818710599841114522691795052575419966155776733) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G011082P07AtanPositive.lo = N3.frac (225080774867904139268007335882950849665236830624395861034826375461570477065315947494044083800153710454776273510517350902595259947672951891674922999423667437541564517063971) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_59d973d0ab506b5e
  have hBridge46 : q11EdgeS003G011082P07AtanPositive.hi = N3.frac (225080774868052959787681501781428468267575612489772680760670147729067270427331286977006922019118033210451790891820021395474984818710599841114522691795052575419966155776733) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_19cf5b93384df689
  have hInt47 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (225080774867904139268007335882950849665236830624395861034826375461570477065315947494044083800153710454776273510517350902595259947672951891674922999423667437541564517063971 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (225080774867904139268007335882950849665236830624395861034826375461570477065315947494044083800153710454776273510517350902595259947672951891674922999423667437541564517063971 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082P07AtanShifted.hi) = q11EdgeS003G011082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (225080774868052959787681501781428468267575612489772680760670147729067270427331286977006922019118033210451790891820021395474984818710599841114522691795052575419966155776733 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (225080774868052959787681501781428468267575612489772680760670147729067270427331286977006922019118033210451790891820021395474984818710599841114522691795052575419966155776733 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082P07AtanShifted.lo) = q11EdgeS003G011082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G011082P07AtanValue_exact : atanI q11EdgeS003G011082P07AtanArgument = q11EdgeS003G011082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G011082P07AtanArgument q11EdgeS003G011082P07AtanMagnitude q11EdgeS003G011082P07AtanPositive q11EdgeS003G011082P07AtanValue
    q11EdgeS003G011082P07AtanMagnitude_exact q11EdgeS003G011082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P07AtanArgument = N3.frac (3091194330460641467) (611330080859375000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (611330080859375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 611330080859374999 rfl
  have hInt7 : (0 : Int) * 611330080859375000 ≤ (3091194330460641467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3091194330460641467 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G011082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082P07AtanPositive.lo = N3.frac (225080774867904139268007335882950849665236830624395861034826375461570477065315947494044083800153710454776273510517350902595259947672951891674922999423667437541564517063971) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_59d973d0ab506b5e
  have hBridge10 : q11EdgeS003G011082P07AtanPositive.hi = N3.frac (225080774868052959787681501781428468267575612489772680760670147729067270427331286977006922019118033210451790891820021395474984818710599841114522691795052575419966155776733) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_19cf5b93384df689
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1512434006341 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) ≤ (225080774867904139268007335882950849665236830624395861034826375461570477065315947494044083800153710454776273510517350902595259947672951891674922999423667437541564517063971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 58826058432737909760111766504375445034613070819512436244370213121922043364396838751602845709693862380101864077275560160116925165775876645099458776356413814730082532458496 rfl
  have hInt13 : (225080774867904139268007335882950849665236830624395861034826375461570477065315947494044083800153710454776273510517350902595259947672951891674922999423667437541564517063971 : Int) * 1099511627776 < ((1512434006341 : Int)+1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 104803513580625139039986033892463160047505449426414691599063358073801441697579995992623118988482132780211624344384089385570875927429698117515047088859586185269917467541503 rfl
  have hBridge14 : (rdn q11EdgeS003G011082P07AtanPositive.lo) = N3.frac (1512434006341) 1099511627776 := root129_rdn_cert (1512434006341 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1512434006343 : Int)-1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) < (225080774868052959787681501781428468267575612489772680760670147729067270427331286977006922019118033210451790891820021395474984818710599841114522691795052575419966155776733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 58826378252787241130209955869148929365951302954177409308582408255996121096132473457784106973743925606868476617566421356065099139333106635575475383635994748904886457335807 rfl
  have hInt17 : (225080774868052959787681501781428468267575612489772680760670147729067270427331286977006922019118033210451790891820021395474984818710599841114522691795052575419966155776733 : Int) * 1099511627776 ≤ (1512434006343 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104803193760575807669887844527689675716167217291749718534851162939727363965844361286441857724432069553445011804093228189622701953872468127039030481580005251095113542664192 rfl
  have hBridge18 : (rup q11EdgeS003G011082P07AtanPositive.hi) = N3.frac (1512434006343) 1099511627776 := root129_rup_cert (1512434006343 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G011082P07AtanValue.lo = N3.frac (1512434006341) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G011082P07AtanValue.hi = N3.frac (1512434006343) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1512434006341 : Int) * 1099511627776 = (1512434006341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G011082P07AtanPositive.lo) = q11EdgeS003G011082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1512434006343 : Int) * 1099511627776 = (1512434006343 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G011082P07AtanPositive.hi) = q11EdgeS003G011082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G011082P07 : EV := ⟨⟨((-166695012325 : Rat) / 274877906944), ((-666780049297 : Rat) / 1099511627776)⟩, ⟨((534979714091 : Rat) / 2199023255552), ((267489857047 : Rat) / 1099511627776)⟩, ⟨((1512434006341 : Rat) / 1099511627776), ((1512434006343 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G011082P07AtU_exact : edge q11EdgeS003G011082P07U q11EdgeS003G011082Y = q11EdgeS003G011082P07 := by
  refine q11Edge082_exact q11EdgeS003G011082P07U q11EdgeS003G011082Y q11EdgeS003G011082P07LogArgument q11EdgeS003G011082P07AtanArgument q11EdgeS003G011082P07LogValue q11EdgeS003G011082P07AtanValue q11EdgeS003G011082P07
    q11EdgeS003G011082P07LogArgument_exact q11EdgeS003G011082P07AtanArgument_exact q11EdgeS003G011082P07LogValue_exact q11EdgeS003G011082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P07U = N3.frac (3091194330460641467) (2470596681531805625) := rfl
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
  have hInt17 : 0 < (2470596681531805625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2470596681531805624 rfl
  have hInt18 : (0 : Int) * 2470596681531805625 ≤ (3091194330460641467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3091194330460641467 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G011082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3952954690450889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3952954690450888 rfl
  have hInt22 : (0 : Int) * 3952954690450889 ≤ (978128129375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 978128129375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G011082P07LogValue.lo = N3.frac (534979714091) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G011082P07LogValue.hi = N3.frac (267489857047) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (534979714091 : Int) * (2199023255552 : Int) = (534979714091 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P07LogValue.lo) = N3.frac (534979714091) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (267489857047 : Int) * (1099511627776 : Int) = (267489857047 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P07LogValue.hi) = N3.frac (267489857047) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G011082P07AtanValue.lo = N3.frac (1512434006341) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G011082P07AtanValue.hi = N3.frac (1512434006343) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((534979714091 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1664043541461 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1664043541461) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2470596681531805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5432899557778038959720366080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3091194330460641467 : Int) * (-1664043541461 : Int) * (5432899557778038959720366080000 : Int) = (-5143881961003890574220470363287 : Int) * 2470596681531805625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P07LogValue.lo) - (1 : Rat))) = N3.frac (-5143881961003890574220470363287) (5432899557778038959720366080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (978128129375000 : Int) * (1512434006341 : Int) * (543289955777803895972036608 : Int) = (184919280678182402295859375 : Int) * 3952954690450889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G011082Y * q11EdgeS003G011082P07AtanValue.lo) = N3.frac (184919280678182402295859375) (543289955777803895972036608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5432899557778038959720366080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5432899557778038959720366080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5143881961003890574220470363287 : Int) * 543289955777803895972036608 + (184919280678182402295859375 : Int) * 5432899557778038959720366080000) * (5432899557778038959720366080000 : Int) = (-3294689154222066551261876613287 : Int) * 5432899557778038959720366080000 * 543289955777803895972036608 := rfl
  have hBridge57 : ((q11EdgeS003G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P07AtanValue.lo)) = N3.frac (-3294689154222066551261876613287) (5432899557778038959720366080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((267489857047 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-832021770729 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P07LogValue.hi) - (1 : Rat)) = N3.frac (-832021770729) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2470596681531805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2716449778889019479860183040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3091194330460641467 : Int) * (-832021770729 : Int) * (2716449778889019479860183040000 : Int) = (-2571940980497308495614544219443 : Int) * 2470596681531805625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P07LogValue.hi) - (1 : Rat))) = N3.frac (-2571940980497308495614544219443) (2716449778889019479860183040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (978128129375000 : Int) * (1512434006343 : Int) * (543289955777803895972036608 : Int) = (184919280678426934328203125 : Int) * 3952954690450889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G011082Y * q11EdgeS003G011082P07AtanValue.hi) = N3.frac (184919280678426934328203125) (543289955777803895972036608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2716449778889019479860183040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2716449778889019479860183040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2571940980497308495614544219443 : Int) * 543289955777803895972036608 + (184919280678426934328203125 : Int) * 2716449778889019479860183040000) * (2716449778889019479860183040000 : Int) = (-1647344577105173823973528594443 : Int) * 2716449778889019479860183040000 * 543289955777803895972036608 := rfl
  have hBridge77 : ((q11EdgeS003G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P07AtanValue.hi)) = N3.frac (-1647344577105173823973528594443) (2716449778889019479860183040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5432899557778038959720366080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-666780049300 : Int) * 5432899557778038959720366080000 ≤ (-3294689154222066551261876613287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2551919263117907108792304140288 rfl
  have hInt80 : (-3294689154222066551261876613287 : Int) * 1099511627776 < ((-666780049300 : Int)+1) * 5432899557778038959720366080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2880980294660131850928061939711 rfl
  have hBridge81 : (rdn ((q11EdgeS003G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P07AtanValue.lo))) = N3.frac (-666780049300) 1099511627776 := root129_rdn_cert (-666780049300 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2716449778889019479860183040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-666780049297 : Int)-1) * 2716449778889019479860183040000 < (-1647344577105173823973528594443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2285595303494248347999227871231 rfl
  have hInt84 : (-1647344577105173823973528594443 : Int) * 1099511627776 ≤ (-666780049297 : Int) * 2716449778889019479860183040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 430854475394771131860955168768 rfl
  have hBridge85 : (rup ((q11EdgeS003G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P07AtanValue.hi))) = N3.frac (-666780049297) 1099511627776 := root129_rup_cert (-666780049297 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G011082P07.g.lo = N3.frac (-166695012325) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-666780049300 : Int) * 274877906944 = (-166695012325 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P07AtanValue.lo))) = q11EdgeS003G011082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G011082P07.g.hi = N3.frac (-666780049297) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-666780049297 : Int) * 1099511627776 = (-666780049297 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P07AtanValue.hi))) = q11EdgeS003G011082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G011082P07.l.lo = N3.frac (534979714091) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (534979714091 : Int) * 2199023255552 = (534979714091 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P07LogValue.lo) = q11EdgeS003G011082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G011082P07.l.hi = N3.frac (267489857047) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (267489857047 : Int) * 1099511627776 = (267489857047 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P07LogValue.hi) = q11EdgeS003G011082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G011082P07.a.lo = N3.frac (1512434006341) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1512434006341 : Int) * 1099511627776 = (1512434006341 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G011082P07AtanValue.lo = q11EdgeS003G011082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G011082P07.a.hi = N3.frac (1512434006343) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1512434006343 : Int) * 1099511627776 = (1512434006343 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G011082P07AtanValue.hi = q11EdgeS003G011082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G011082P07_exact : edge (q11EdgeS003G011082X - pinnedEdge 7) q11EdgeS003G011082Y = q11EdgeS003G011082P07 := by
  rw [q11EdgeS003G011082P07U_exact]
  exact q11EdgeS003G011082P07AtU_exact

end Li2Lean.P0.Q11Data
end
