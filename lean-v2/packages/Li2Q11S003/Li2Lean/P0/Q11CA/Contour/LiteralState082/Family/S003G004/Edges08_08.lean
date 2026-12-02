/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G004.Coordinates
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
def q11EdgeS003G004082P08U : Rat := ((1429443003387094352191 : Rat) / 1261467645059924045000)
def q11EdgeS003G004082P08LogArgument : Rat := ((2118479146755751241110952376644169946500481 : Rat) / 1591300619533030512853638941169162025000000)
def q11EdgeS003G004082P08AtanArgument : Rat := ((1429443003387094352191 : Rat) / 274174847175000000000)
theorem q11EdgeS003G004082P08U_exact : q11EdgeS003G004082X - pinnedEdge 8 = q11EdgeS003G004082P08U := by
  have hBridge1 : q11EdgeS003G004082X = N3.frac (3006277559711999408441) (1261467645059924045000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006277559711999408441 : Int) * 32 - (40 : Int) * 1261467645059924045000) * (1261467645059924045000 : Int) = (1429443003387094352191 : Int) * 1261467645059924045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G004082X - pinnedEdge 8) = N3.frac (1429443003387094352191) (1261467645059924045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G004082P08U = N3.frac (1429443003387094352191) (1261467645059924045000) := rfl
  have hInt9 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1429443003387094352191 : Int) * 1261467645059924045000 = (1429443003387094352191 : Int) * 1261467645059924045000 := rfl
  have hBridge12 : (q11EdgeS003G004082X - pinnedEdge 8) = q11EdgeS003G004082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G004082P08LogArgument_exact : q11EdgeS003G004082P08U ^ 2 + q11EdgeS003G004082Y ^ 2 = q11EdgeS003G004082P08LogArgument := by
  have hBridge1 : q11EdgeS003G004082P08U = N3.frac (1429443003387094352191) (1261467645059924045000) := rfl
  have hInt2 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1429443003387094352191 : Int) * (1429443003387094352191 : Int) * (1591300619533030512853638941169162025000000 : Int) = (2043307299932316635630327376644169946500481 : Int) * 1261467645059924045000 * 1261467645059924045000 := rfl
  have hBridge6 : (q11EdgeS003G004082P08U * q11EdgeS003G004082P08U) = N3.frac (2043307299932316635630327376644169946500481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P08U ^ 2) = (q11EdgeS003G004082P08U * q11EdgeS003G004082P08U) := pow_two q11EdgeS003G004082P08U
  have hBridge8 : (q11EdgeS003G004082P08U ^ 2) = N3.frac (2043307299932316635630327376644169946500481) (1591300619533030512853638941169162025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt10 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63652024781321220514145557646766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54834969435000000 : Int) * (54834969435000000 : Int) * (63652024781321220514145557646766481 : Int) = (3006873872937384219225000000000000 : Int) * 252293529011984809 * 252293529011984809 := rfl
  have hBridge14 : (q11EdgeS003G004082Y * q11EdgeS003G004082Y) = N3.frac (3006873872937384219225000000000000) (63652024781321220514145557646766481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G004082Y ^ 2) = (q11EdgeS003G004082Y * q11EdgeS003G004082Y) := pow_two q11EdgeS003G004082Y
  have hBridge16 : (q11EdgeS003G004082Y ^ 2) = N3.frac (3006873872937384219225000000000000) (63652024781321220514145557646766481) := hBridge15.trans hBridge14
  have hInt17 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63652024781321220514145557646766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2043307299932316635630327376644169946500481 : Int) * 63652024781321220514145557646766481 + (3006873872937384219225000000000000 : Int) * 1591300619533030512853638941169162025000000) * (1591300619533030512853638941169162025000000 : Int) = (2118479146755751241110952376644169946500481 : Int) * 1591300619533030512853638941169162025000000 * 63652024781321220514145557646766481 := rfl
  have hBridge21 : ((q11EdgeS003G004082P08U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = N3.frac (2118479146755751241110952376644169946500481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G004082P08LogArgument = N3.frac (2118479146755751241110952376644169946500481) (1591300619533030512853638941169162025000000) := rfl
  have hInt23 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2118479146755751241110952376644169946500481 : Int) * 1591300619533030512853638941169162025000000 = (2118479146755751241110952376644169946500481 : Int) * 1591300619533030512853638941169162025000000 := rfl
  have hBridge26 : ((q11EdgeS003G004082P08U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = q11EdgeS003G004082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G004082P08AtanArgument_exact : q11EdgeS003G004082P08U / q11EdgeS003G004082Y = q11EdgeS003G004082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G004082P08U = N3.frac (1429443003387094352191) (1261467645059924045000) := rfl
  have hBridge2 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54834969435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1429443003387094352191 : Int) * 252293529011984809 * (274174847175000000000 : Int) = (1429443003387094352191 : Int) * 1261467645059924045000 * (54834969435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G004082P08U / q11EdgeS003G004082Y) = N3.frac (1429443003387094352191) (274174847175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G004082P08AtanArgument = N3.frac (1429443003387094352191) (274174847175000000000) := rfl
  have hInt10 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1429443003387094352191 : Int) * 274174847175000000000 = (1429443003387094352191 : Int) * 274174847175000000000 := rfl
  have hBridge13 : (q11EdgeS003G004082P08U / q11EdgeS003G004082Y) = q11EdgeS003G004082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G004082P08LogK : Int := 0
def q11EdgeS003G004082P08LogDown : Rat := ((182970805961 : Rat) / 137438953472)
def q11EdgeS003G004082P08LogUp : Rat := ((1463766447689 : Rat) / 1099511627776)
def q11EdgeS003G004082P08LogY : Rat := ((45531852489 : Rat) / 320409759433)
theorem q11EdgeS003G004082P08LogK_exact : logRed q11EdgeS003G004082P08LogArgument = q11EdgeS003G004082P08LogK := by
  have hBridge1 : q11EdgeS003G004082P08LogArgument = N3.frac (2118479146755751241110952376644169946500481) (1591300619533030512853638941169162025000000) := rfl
  have hInt2 : (1591300619533030512853638941169162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (546852869021581453636285839980645364497921 : Int) * 2118479146755751241110952376644169946500481 + (-728018568676066327168698781937762525593102 : Int) * 1591300619533030512853638941169162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G004082P08LogArgument.num = (2118479146755751241110952376644169946500481 : Int) ∧ q11EdgeS003G004082P08LogArgument.den = (1591300619533030512853638941169162025000000 : Nat) := N3.canonical hInt2 (546852869021581453636285839980645364497921) (-728018568676066327168698781937762525593102) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2118479146755751241110952376644169946500481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2118479146755751241110952376644169946500481 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2118479146755751241110952376644169946500481 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1591300619533030512853638941169162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1591300619533030512853638941169162025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1591300619533030512853638941169162025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2118479146755751241110952376644169946500481 : Int) * 1 * (1591300619533030512853638941169162025000000 : Int) = (2118479146755751241110952376644169946500481 : Int) * 1591300619533030512853638941169162025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G004082P08LogArgument / pow2z (0 : Int)) = N3.frac (2118479146755751241110952376644169946500481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1591300619533030512853638941169162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1591300619533030512853638941169162024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2118479146755751241110952376644169946500481 : Int) * 3 ≤ (4 : Int) * 1591300619533030512853638941169162025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9765037864868328081698634744138260498557 rfl
  have hBridge42 : (q11EdgeS003G004082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1591300619533030512853638941169162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1591300619533030512853638941169162024999999 rfl
  have hInt45 : (2 : Int) * 1591300619533030512853638941169162025000000 ≤ (2118479146755751241110952376644169946500481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3172836201201192697625579247594185789501443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G004082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G004082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G004082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2118479146755751241110952376644169946500481 : Int) - (Nat.log2 1591300619533030512853638941169162025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G004082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G004082P08LogDown_exact : rdn (q11EdgeS003G004082P08LogArgument / pow2z q11EdgeS003G004082P08LogK) = q11EdgeS003G004082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G004082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G004082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P08LogArgument = N3.frac (2118479146755751241110952376644169946500481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2118479146755751241110952376644169946500481 : Int) * 1 * (1591300619533030512853638941169162025000000 : Int) = (2118479146755751241110952376644169946500481 : Int) * 1591300619533030512853638941169162025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P08LogArgument / pow2z q11EdgeS003G004082P08LogK) = N3.frac (2118479146755751241110952376644169946500481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1591300619533030512853638941169162025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1463766447688 : Int) * 1591300619533030512853638941169162025000000 ≤ (2118479146755751241110952376644169946500481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1349937422551601486317227391164050876960256 rfl
  have hInt18 : (2118479146755751241110952376644169946500481 : Int) * 1099511627776 < ((1463766447688 : Int)+1) * 1591300619533030512853638941169162025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 241363196981429026536411550005111148039743 rfl
  have hBridge19 : (rdn (q11EdgeS003G004082P08LogArgument / pow2z q11EdgeS003G004082P08LogK)) = N3.frac (1463766447688) 1099511627776 := root129_rdn_cert (1463766447688 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082P08LogDown = N3.frac (182970805961) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1463766447688 : Int) * 137438953472 = (182970805961 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G004082P08LogArgument / pow2z q11EdgeS003G004082P08LogK)) = q11EdgeS003G004082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082P08LogUp_exact : rup (q11EdgeS003G004082P08LogArgument / pow2z q11EdgeS003G004082P08LogK) = q11EdgeS003G004082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G004082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G004082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P08LogArgument = N3.frac (2118479146755751241110952376644169946500481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2118479146755751241110952376644169946500481 : Int) * 1 * (1591300619533030512853638941169162025000000 : Int) = (2118479146755751241110952376644169946500481 : Int) * 1591300619533030512853638941169162025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P08LogArgument / pow2z q11EdgeS003G004082P08LogK) = N3.frac (2118479146755751241110952376644169946500481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1591300619533030512853638941169162025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1463766447689 : Int)-1) * 1591300619533030512853638941169162025000000 < (2118479146755751241110952376644169946500481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1349937422551601486317227391164050876960255 rfl
  have hInt18 : (2118479146755751241110952376644169946500481 : Int) * 1099511627776 ≤ (1463766447689 : Int) * 1591300619533030512853638941169162025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 241363196981429026536411550005111148039744 rfl
  have hBridge19 : (rup (q11EdgeS003G004082P08LogArgument / pow2z q11EdgeS003G004082P08LogK)) = N3.frac (1463766447689) 1099511627776 := root129_rup_cert (1463766447689 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082P08LogUp = N3.frac (1463766447689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1463766447689 : Int) * 1099511627776 = (1463766447689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G004082P08LogArgument / pow2z q11EdgeS003G004082P08LogK)) = q11EdgeS003G004082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082P08LogY_exact : logCoordinate q11EdgeS003G004082P08LogDown = q11EdgeS003G004082P08LogY := by
  have hBridge1 : q11EdgeS003G004082P08LogDown = N3.frac (182970805961) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((182970805961 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (45531852489 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G004082P08LogDown - (1 : Rat)) = N3.frac (45531852489) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((182970805961 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (320409759433 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G004082P08LogDown + (1 : Rat)) = N3.frac (320409759433) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45531852489 : Int) * 137438953472 * (320409759433 : Int) = (45531852489 : Int) * 137438953472 * (320409759433 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G004082P08LogDown - (1 : Rat)) / (q11EdgeS003G004082P08LogDown + (1 : Rat))) = N3.frac (45531852489) (320409759433) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G004082P08LogDown = ((q11EdgeS003G004082P08LogDown - (1 : Rat)) / (q11EdgeS003G004082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G004082P08LogDown = N3.frac (45531852489) (320409759433) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G004082P08LogY = N3.frac (45531852489) (320409759433) := rfl
  have hInt23 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45531852489 : Int) * 320409759433 = (45531852489 : Int) * 320409759433 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G004082P08LogDown = q11EdgeS003G004082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G004082P08LogH0 : Rat := ((4420458833437455202937908844217710011039138866188187759982219283864964887641758053496315663037073155741827487991621068 : Rat) / 4390541518797142768311742520955279819640546013240039906626706178301904988460479073757036845799957283134591711060382865)
def q11EdgeS003G004082P08LogH1 : Rat := ((43292555591311161156620626058490675962757910350079991982982926237389055239387854100269235164129 : Rat) / 128300358922990264325852875632553078043341379234247610105210902853076902102728371878358019980355)
def q11EdgeS003G004082P08LogH2 : Rat := ((84536315486658149357780566071525795780658912565555119284221663400545888 : Rat) / 416576862615896636841228189305670203567013516859795898308017242540270065)
def q11EdgeS003G004082P08LogH3 : Rat := ((117786286984022542917413391607432737627987668375 : Rat) / 811546985169692248426780429973689674076229598317)
def q11EdgeS003G004082P08LogH4 : Rat := ((1147944899658762756752468 : Rat) / 10163578980051380315667411)
def q11EdgeS003G004082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082P08LogP1 : Rat := ((2073149591080055495121 : Rat) / 102662413939912932481489)
def q11EdgeS003G004082P08LogP2 : Rat := ((4297949226995401314941216173321068454804641 : Rat) / 10539571235970029200347797791866099663327657121)
def q11EdgeS003G004082P08LogP3 : Rat := ((8910291682428356848323280570220871694526354560101950946583656561 : Rat) / 1082017824976354900886306985209532996277957186648820515085759071533169)
def q11EdgeS003G004082P08LogP4 : Rat := ((18472367557830367699212788353034638257890819986829866103104128281988425800437475138881 : Rat) / 111082561838086808940132359855024309994234960375971956801048400738594720435262659634942008641)
def q11EdgeS003G004082P08LogP5 : Rat := ((38295981248796510173901810882753289286716476086949540777441435008289973439544481739089206158317246692899601 : Rat) / 11404003944927643554056474080403324206858561073350753004225210852732220749247997594174121677402486449700238210546449)
def q11EdgeS003G004082P08LogP6 : Rat := ((79393297865951958049268814613087953921318264786160153321879635147371093392761902106942429305956210768221839913406768393198346721 : Rat) / 1170762573566561787570744003549548489990400875812379115571054374830984459127621732004216523761560769079462436728367718674301197536267182561)
theorem q11EdgeS003G004082P08LogH6_exact : hsum (q11EdgeS003G004082P08LogY ^ 2) 6 0 = q11EdgeS003G004082P08LogH6 := by
  have hBridge1 : q11EdgeS003G004082P08LogY = N3.frac (45531852489) (320409759433) := rfl
  have hInt2 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45531852489 : Int) * (45531852489 : Int) * (102662413939912932481489 : Int) = (2073149591080055495121 : Int) * 320409759433 * 320409759433 := rfl
  have hBridge6 : (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) = N3.frac (2073149591080055495121) (102662413939912932481489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P08LogY ^ 2) = (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) := pow_two q11EdgeS003G004082P08LogY
  have hBridge8 : (q11EdgeS003G004082P08LogY ^ 2) = N3.frac (2073149591080055495121) (102662413939912932481489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G004082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G004082P08LogH5_exact : hsum (q11EdgeS003G004082P08LogY ^ 2) 5 1 = q11EdgeS003G004082P08LogH5 := by
  have hBridge1 : q11EdgeS003G004082P08LogY = N3.frac (45531852489) (320409759433) := rfl
  have hInt2 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45531852489 : Int) * (45531852489 : Int) * (102662413939912932481489 : Int) = (2073149591080055495121 : Int) * 320409759433 * 320409759433 := rfl
  have hBridge6 : (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) = N3.frac (2073149591080055495121) (102662413939912932481489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P08LogY ^ 2) = (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) := pow_two q11EdgeS003G004082P08LogY
  have hBridge8 : (q11EdgeS003G004082P08LogY ^ 2) = N3.frac (2073149591080055495121) (102662413939912932481489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2073149591080055495121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 102662413939912932481489 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G004082P08LogY ^ 2) * q11EdgeS003G004082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082P08LogY ^ 2) * q11EdgeS003G004082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082P08LogY ^ 2) * q11EdgeS003G004082P08LogH6)) = q11EdgeS003G004082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P08LogY ^ 2) 5 0 q11EdgeS003G004082P08LogH6 q11EdgeS003G004082P08LogH5 q11EdgeS003G004082P08LogH6_exact hBridge32
theorem q11EdgeS003G004082P08LogH4_exact : hsum (q11EdgeS003G004082P08LogY ^ 2) 4 2 = q11EdgeS003G004082P08LogH4 := by
  have hBridge1 : q11EdgeS003G004082P08LogY = N3.frac (45531852489) (320409759433) := rfl
  have hInt2 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45531852489 : Int) * (45531852489 : Int) * (102662413939912932481489 : Int) = (2073149591080055495121 : Int) * 320409759433 * 320409759433 := rfl
  have hBridge6 : (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) = N3.frac (2073149591080055495121) (102662413939912932481489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P08LogY ^ 2) = (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) := pow_two q11EdgeS003G004082P08LogY
  have hBridge8 : (q11EdgeS003G004082P08LogY ^ 2) = N3.frac (2073149591080055495121) (102662413939912932481489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P08LogH4 = N3.frac (1147944899658762756752468) (10163578980051380315667411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1129286553339042257296379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2073149591080055495121 : Int) * (1 : Int) * (1129286553339042257296379 : Int) = (2073149591080055495121 : Int) * 102662413939912932481489 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G004082P08LogY ^ 2) * q11EdgeS003G004082P08LogH5) = N3.frac (2073149591080055495121) (1129286553339042257296379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1129286553339042257296379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10163578980051380315667411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1129286553339042257296379 + (2073149591080055495121 : Int) * 9) * (10163578980051380315667411 : Int) = (1147944899658762756752468 : Int) * 9 * 1129286553339042257296379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082P08LogY ^ 2) * q11EdgeS003G004082P08LogH5)) = N3.frac (1147944899658762756752468) (10163578980051380315667411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10163578980051380315667411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10163578980051380315667411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1147944899658762756752468 : Int) * 10163578980051380315667411 = (1147944899658762756752468 : Int) * 10163578980051380315667411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082P08LogY ^ 2) * q11EdgeS003G004082P08LogH5)) = q11EdgeS003G004082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P08LogY ^ 2) 4 1 q11EdgeS003G004082P08LogH5 q11EdgeS003G004082P08LogH4 q11EdgeS003G004082P08LogH5_exact hBridge32
theorem q11EdgeS003G004082P08LogH3_exact : hsum (q11EdgeS003G004082P08LogY ^ 2) 3 3 = q11EdgeS003G004082P08LogH3 := by
  have hBridge1 : q11EdgeS003G004082P08LogY = N3.frac (45531852489) (320409759433) := rfl
  have hInt2 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45531852489 : Int) * (45531852489 : Int) * (102662413939912932481489 : Int) = (2073149591080055495121 : Int) * 320409759433 * 320409759433 := rfl
  have hBridge6 : (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) = N3.frac (2073149591080055495121) (102662413939912932481489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P08LogY ^ 2) = (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) := pow_two q11EdgeS003G004082P08LogY
  have hBridge8 : (q11EdgeS003G004082P08LogY ^ 2) = N3.frac (2073149591080055495121) (102662413939912932481489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P08LogH3 = N3.frac (117786286984022542917413391607432737627987668375) (811546985169692248426780429973689674076229598317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P08LogH4 = N3.frac (1147944899658762756752468) (10163578980051380315667411) := rfl
  have hInt19 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10163578980051380315667411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (115935283595670321203825775710527096296604228331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2073149591080055495121 : Int) * (1147944899658762756752468 : Int) * (115935283595670321203825775710527096296604228331 : Int) = (264429055478888816226802270986520190197634292 : Int) * 102662413939912932481489 * 10163578980051380315667411 := rfl
  have hBridge23 : ((q11EdgeS003G004082P08LogY ^ 2) * q11EdgeS003G004082P08LogH4) = N3.frac (264429055478888816226802270986520190197634292) (115935283595670321203825775710527096296604228331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (115935283595670321203825775710527096296604228331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (811546985169692248426780429973689674076229598317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 115935283595670321203825775710527096296604228331 + (264429055478888816226802270986520190197634292 : Int) * 7) * (811546985169692248426780429973689674076229598317 : Int) = (117786286984022542917413391607432737627987668375 : Int) * 7 * 115935283595670321203825775710527096296604228331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082P08LogY ^ 2) * q11EdgeS003G004082P08LogH4)) = N3.frac (117786286984022542917413391607432737627987668375) (811546985169692248426780429973689674076229598317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (811546985169692248426780429973689674076229598317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (811546985169692248426780429973689674076229598317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117786286984022542917413391607432737627987668375 : Int) * 811546985169692248426780429973689674076229598317 = (117786286984022542917413391607432737627987668375 : Int) * 811546985169692248426780429973689674076229598317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082P08LogY ^ 2) * q11EdgeS003G004082P08LogH4)) = q11EdgeS003G004082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P08LogY ^ 2) 3 2 q11EdgeS003G004082P08LogH4 q11EdgeS003G004082P08LogH3 q11EdgeS003G004082P08LogH4_exact hBridge32
theorem q11EdgeS003G004082P08LogH2_exact : hsum (q11EdgeS003G004082P08LogY ^ 2) 2 4 = q11EdgeS003G004082P08LogH2 := by
  have hBridge1 : q11EdgeS003G004082P08LogY = N3.frac (45531852489) (320409759433) := rfl
  have hInt2 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45531852489 : Int) * (45531852489 : Int) * (102662413939912932481489 : Int) = (2073149591080055495121 : Int) * 320409759433 * 320409759433 := rfl
  have hBridge6 : (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) = N3.frac (2073149591080055495121) (102662413939912932481489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P08LogY ^ 2) = (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) := pow_two q11EdgeS003G004082P08LogY
  have hBridge8 : (q11EdgeS003G004082P08LogY ^ 2) = N3.frac (2073149591080055495121) (102662413939912932481489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P08LogH2 = N3.frac (84536315486658149357780566071525795780658912565555119284221663400545888) (416576862615896636841228189305670203567013516859795898308017242540270065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P08LogH3 = N3.frac (117786286984022542917413391607432737627987668375) (811546985169692248426780429973689674076229598317) := rfl
  have hInt19 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (811546985169692248426780429973689674076229598317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83315372523179327368245637861134040713402703371959179661603448508054013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2073149591080055495121 : Int) * (117786286984022542917413391607432737627987668375 : Int) * (83315372523179327368245637861134040713402703371959179661603448508054013 : Int) = (244188592695764397906985642078351013451241838719187924523642978498375 : Int) * 102662413939912932481489 * 811546985169692248426780429973689674076229598317 := rfl
  have hBridge23 : ((q11EdgeS003G004082P08LogY ^ 2) * q11EdgeS003G004082P08LogH3) = N3.frac (244188592695764397906985642078351013451241838719187924523642978498375) (83315372523179327368245637861134040713402703371959179661603448508054013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83315372523179327368245637861134040713402703371959179661603448508054013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (416576862615896636841228189305670203567013516859795898308017242540270065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83315372523179327368245637861134040713402703371959179661603448508054013 + (244188592695764397906985642078351013451241838719187924523642978498375 : Int) * 5) * (416576862615896636841228189305670203567013516859795898308017242540270065 : Int) = (84536315486658149357780566071525795780658912565555119284221663400545888 : Int) * 5 * 83315372523179327368245637861134040713402703371959179661603448508054013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082P08LogY ^ 2) * q11EdgeS003G004082P08LogH3)) = N3.frac (84536315486658149357780566071525795780658912565555119284221663400545888) (416576862615896636841228189305670203567013516859795898308017242540270065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (416576862615896636841228189305670203567013516859795898308017242540270065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (416576862615896636841228189305670203567013516859795898308017242540270065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84536315486658149357780566071525795780658912565555119284221663400545888 : Int) * 416576862615896636841228189305670203567013516859795898308017242540270065 = (84536315486658149357780566071525795780658912565555119284221663400545888 : Int) * 416576862615896636841228189305670203567013516859795898308017242540270065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082P08LogY ^ 2) * q11EdgeS003G004082P08LogH3)) = q11EdgeS003G004082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P08LogY ^ 2) 2 3 q11EdgeS003G004082P08LogH3 q11EdgeS003G004082P08LogH2 q11EdgeS003G004082P08LogH3_exact hBridge32
theorem q11EdgeS003G004082P08LogH1_exact : hsum (q11EdgeS003G004082P08LogY ^ 2) 1 5 = q11EdgeS003G004082P08LogH1 := by
  have hBridge1 : q11EdgeS003G004082P08LogY = N3.frac (45531852489) (320409759433) := rfl
  have hInt2 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45531852489 : Int) * (45531852489 : Int) * (102662413939912932481489 : Int) = (2073149591080055495121 : Int) * 320409759433 * 320409759433 := rfl
  have hBridge6 : (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) = N3.frac (2073149591080055495121) (102662413939912932481489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P08LogY ^ 2) = (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) := pow_two q11EdgeS003G004082P08LogY
  have hBridge8 : (q11EdgeS003G004082P08LogY ^ 2) = N3.frac (2073149591080055495121) (102662413939912932481489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P08LogH1 = N3.frac (43292555591311161156620626058490675962757910350079991982982926237389055239387854100269235164129) (128300358922990264325852875632553078043341379234247610105210902853076902102728371878358019980355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P08LogH2 = N3.frac (84536315486658149357780566071525795780658912565555119284221663400545888) (416576862615896636841228189305670203567013516859795898308017242540270065) := rfl
  have hInt19 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (416576862615896636841228189305670203567013516859795898308017242540270065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42766786307663421441950958544184359347780459744749203368403634284358967367576123959452673326785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2073149591080055495121 : Int) * (84536315486658149357780566071525795780658912565555119284221663400545888 : Int) * (42766786307663421441950958544184359347780459744749203368403634284358967367576123959452673326785 : Int) = (175256427882579904889889171435438871659150201776929538193097317676695957270576713605520612448 : Int) * 102662413939912932481489 * 416576862615896636841228189305670203567013516859795898308017242540270065 := rfl
  have hBridge23 : ((q11EdgeS003G004082P08LogY ^ 2) * q11EdgeS003G004082P08LogH2) = N3.frac (175256427882579904889889171435438871659150201776929538193097317676695957270576713605520612448) (42766786307663421441950958544184359347780459744749203368403634284358967367576123959452673326785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42766786307663421441950958544184359347780459744749203368403634284358967367576123959452673326785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128300358922990264325852875632553078043341379234247610105210902853076902102728371878358019980355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42766786307663421441950958544184359347780459744749203368403634284358967367576123959452673326785 + (175256427882579904889889171435438871659150201776929538193097317676695957270576713605520612448 : Int) * 3) * (128300358922990264325852875632553078043341379234247610105210902853076902102728371878358019980355 : Int) = (43292555591311161156620626058490675962757910350079991982982926237389055239387854100269235164129 : Int) * 3 * 42766786307663421441950958544184359347780459744749203368403634284358967367576123959452673326785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082P08LogY ^ 2) * q11EdgeS003G004082P08LogH2)) = N3.frac (43292555591311161156620626058490675962757910350079991982982926237389055239387854100269235164129) (128300358922990264325852875632553078043341379234247610105210902853076902102728371878358019980355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128300358922990264325852875632553078043341379234247610105210902853076902102728371878358019980355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128300358922990264325852875632553078043341379234247610105210902853076902102728371878358019980355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43292555591311161156620626058490675962757910350079991982982926237389055239387854100269235164129 : Int) * 128300358922990264325852875632553078043341379234247610105210902853076902102728371878358019980355 = (43292555591311161156620626058490675962757910350079991982982926237389055239387854100269235164129 : Int) * 128300358922990264325852875632553078043341379234247610105210902853076902102728371878358019980355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082P08LogY ^ 2) * q11EdgeS003G004082P08LogH2)) = q11EdgeS003G004082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P08LogY ^ 2) 1 4 q11EdgeS003G004082P08LogH2 q11EdgeS003G004082P08LogH1 q11EdgeS003G004082P08LogH2_exact hBridge32
theorem q11EdgeS003G004082P08LogH0_exact : hsum (q11EdgeS003G004082P08LogY ^ 2) 0 6 = q11EdgeS003G004082P08LogH0 := by
  have hBridge1 : q11EdgeS003G004082P08LogY = N3.frac (45531852489) (320409759433) := rfl
  have hInt2 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45531852489 : Int) * (45531852489 : Int) * (102662413939912932481489 : Int) = (2073149591080055495121 : Int) * 320409759433 * 320409759433 := rfl
  have hBridge6 : (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) = N3.frac (2073149591080055495121) (102662413939912932481489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P08LogY ^ 2) = (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) := pow_two q11EdgeS003G004082P08LogY
  have hBridge8 : (q11EdgeS003G004082P08LogY ^ 2) = N3.frac (2073149591080055495121) (102662413939912932481489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P08LogH0 = N3.frac (4420458833437455202937908844217710011039138866188187759982219283864964887641758053496315663037073155741827487991621068) (4390541518797142768311742520955279819640546013240039906626706178301904988460479073757036845799957283134591711060382865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P08LogH1 = N3.frac (43292555591311161156620626058490675962757910350079991982982926237389055239387854100269235164129) (128300358922990264325852875632553078043341379234247610105210902853076902102728371878358019980355) := rfl
  have hInt19 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128300358922990264325852875632553078043341379234247610105210902853076902102728371878358019980355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4390541518797142768311742520955279819640546013240039906626706178301904988460479073757036845799957283134591711060382865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2073149591080055495121 : Int) * (43292555591311161156620626058490675962757910350079991982982926237389055239387854100269235164129 : Int) * (4390541518797142768311742520955279819640546013240039906626706178301904988460479073757036845799957283134591711060382865 : Int) = (29917314640312434626166323262430191398592852948147853355513105563059899181278979739278817237115872607235776931238203 : Int) * 102662413939912932481489 * 128300358922990264325852875632553078043341379234247610105210902853076902102728371878358019980355 := rfl
  have hBridge23 : ((q11EdgeS003G004082P08LogY ^ 2) * q11EdgeS003G004082P08LogH1) = N3.frac (29917314640312434626166323262430191398592852948147853355513105563059899181278979739278817237115872607235776931238203) (4390541518797142768311742520955279819640546013240039906626706178301904988460479073757036845799957283134591711060382865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4390541518797142768311742520955279819640546013240039906626706178301904988460479073757036845799957283134591711060382865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4390541518797142768311742520955279819640546013240039906626706178301904988460479073757036845799957283134591711060382865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4390541518797142768311742520955279819640546013240039906626706178301904988460479073757036845799957283134591711060382865 + (29917314640312434626166323262430191398592852948147853355513105563059899181278979739278817237115872607235776931238203 : Int) * 1) * (4390541518797142768311742520955279819640546013240039906626706178301904988460479073757036845799957283134591711060382865 : Int) = (4420458833437455202937908844217710011039138866188187759982219283864964887641758053496315663037073155741827487991621068 : Int) * 1 * 4390541518797142768311742520955279819640546013240039906626706178301904988460479073757036845799957283134591711060382865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082P08LogY ^ 2) * q11EdgeS003G004082P08LogH1)) = N3.frac (4420458833437455202937908844217710011039138866188187759982219283864964887641758053496315663037073155741827487991621068) (4390541518797142768311742520955279819640546013240039906626706178301904988460479073757036845799957283134591711060382865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4390541518797142768311742520955279819640546013240039906626706178301904988460479073757036845799957283134591711060382865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4390541518797142768311742520955279819640546013240039906626706178301904988460479073757036845799957283134591711060382865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4420458833437455202937908844217710011039138866188187759982219283864964887641758053496315663037073155741827487991621068 : Int) * 4390541518797142768311742520955279819640546013240039906626706178301904988460479073757036845799957283134591711060382865 = (4420458833437455202937908844217710011039138866188187759982219283864964887641758053496315663037073155741827487991621068 : Int) * 4390541518797142768311742520955279819640546013240039906626706178301904988460479073757036845799957283134591711060382865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082P08LogY ^ 2) * q11EdgeS003G004082P08LogH1)) = q11EdgeS003G004082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P08LogY ^ 2) 0 5 q11EdgeS003G004082P08LogH1 q11EdgeS003G004082P08LogH0 q11EdgeS003G004082P08LogH1_exact hBridge32
theorem q11EdgeS003G004082P08LogP0_exact : (q11EdgeS003G004082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G004082P08LogP0 := by
  have hBridge1 : q11EdgeS003G004082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G004082P08LogP1_exact : (q11EdgeS003G004082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G004082P08LogP1 := by
  have hBridge1 : q11EdgeS003G004082P08LogP1 = N3.frac (2073149591080055495121) (102662413939912932481489) := rfl
  have hBridge2 : q11EdgeS003G004082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082P08LogY = N3.frac (45531852489) (320409759433) := rfl
  have hInt4 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45531852489 : Int) * (45531852489 : Int) * (102662413939912932481489 : Int) = (2073149591080055495121 : Int) * 320409759433 * 320409759433 := rfl
  have hBridge8 : (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) = N3.frac (2073149591080055495121) (102662413939912932481489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P08LogY ^ 2) = (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) := pow_two q11EdgeS003G004082P08LogY
  have hBridge10 : (q11EdgeS003G004082P08LogY ^ 2) = N3.frac (2073149591080055495121) (102662413939912932481489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2073149591080055495121 : Int) * (102662413939912932481489 : Int) = (2073149591080055495121 : Int) * 1 * 102662413939912932481489 := rfl
  have hBridge15 : (q11EdgeS003G004082P08LogP0 * (q11EdgeS003G004082P08LogY ^ 2)) = N3.frac (2073149591080055495121) (102662413939912932481489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2073149591080055495121 : Int) * 102662413939912932481489 = (2073149591080055495121 : Int) * 102662413939912932481489 := rfl
  have hBridge19 : (q11EdgeS003G004082P08LogP0 * (q11EdgeS003G004082P08LogY ^ 2)) = q11EdgeS003G004082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P08LogY ^ 2) 0 q11EdgeS003G004082P08LogP0 q11EdgeS003G004082P08LogP1 q11EdgeS003G004082P08LogP0_exact hBridge19
theorem q11EdgeS003G004082P08LogP2_exact : (q11EdgeS003G004082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G004082P08LogP2 := by
  have hBridge1 : q11EdgeS003G004082P08LogP2 = N3.frac (4297949226995401314941216173321068454804641) (10539571235970029200347797791866099663327657121) := rfl
  have hBridge2 : q11EdgeS003G004082P08LogP1 = N3.frac (2073149591080055495121) (102662413939912932481489) := rfl
  have hBridge3 : q11EdgeS003G004082P08LogY = N3.frac (45531852489) (320409759433) := rfl
  have hInt4 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45531852489 : Int) * (45531852489 : Int) * (102662413939912932481489 : Int) = (2073149591080055495121 : Int) * 320409759433 * 320409759433 := rfl
  have hBridge8 : (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) = N3.frac (2073149591080055495121) (102662413939912932481489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P08LogY ^ 2) = (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) := pow_two q11EdgeS003G004082P08LogY
  have hBridge10 : (q11EdgeS003G004082P08LogY ^ 2) = N3.frac (2073149591080055495121) (102662413939912932481489) := hBridge9.trans hBridge8
  have hInt11 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10539571235970029200347797791866099663327657121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2073149591080055495121 : Int) * (2073149591080055495121 : Int) * (10539571235970029200347797791866099663327657121 : Int) = (4297949226995401314941216173321068454804641 : Int) * 102662413939912932481489 * 102662413939912932481489 := rfl
  have hBridge15 : (q11EdgeS003G004082P08LogP1 * (q11EdgeS003G004082P08LogY ^ 2)) = N3.frac (4297949226995401314941216173321068454804641) (10539571235970029200347797791866099663327657121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10539571235970029200347797791866099663327657121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10539571235970029200347797791866099663327657121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4297949226995401314941216173321068454804641 : Int) * 10539571235970029200347797791866099663327657121 = (4297949226995401314941216173321068454804641 : Int) * 10539571235970029200347797791866099663327657121 := rfl
  have hBridge19 : (q11EdgeS003G004082P08LogP1 * (q11EdgeS003G004082P08LogY ^ 2)) = q11EdgeS003G004082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P08LogY ^ 2) 1 q11EdgeS003G004082P08LogP1 q11EdgeS003G004082P08LogP2 q11EdgeS003G004082P08LogP1_exact hBridge19
theorem q11EdgeS003G004082P08LogP3_exact : (q11EdgeS003G004082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G004082P08LogP3 := by
  have hBridge1 : q11EdgeS003G004082P08LogP3 = N3.frac (8910291682428356848323280570220871694526354560101950946583656561) (1082017824976354900886306985209532996277957186648820515085759071533169) := rfl
  have hBridge2 : q11EdgeS003G004082P08LogP2 = N3.frac (4297949226995401314941216173321068454804641) (10539571235970029200347797791866099663327657121) := rfl
  have hBridge3 : q11EdgeS003G004082P08LogY = N3.frac (45531852489) (320409759433) := rfl
  have hInt4 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45531852489 : Int) * (45531852489 : Int) * (102662413939912932481489 : Int) = (2073149591080055495121 : Int) * 320409759433 * 320409759433 := rfl
  have hBridge8 : (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) = N3.frac (2073149591080055495121) (102662413939912932481489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P08LogY ^ 2) = (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) := pow_two q11EdgeS003G004082P08LogY
  have hBridge10 : (q11EdgeS003G004082P08LogY ^ 2) = N3.frac (2073149591080055495121) (102662413939912932481489) := hBridge9.trans hBridge8
  have hInt11 : (10539571235970029200347797791866099663327657121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1082017824976354900886306985209532996277957186648820515085759071533169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4297949226995401314941216173321068454804641 : Int) * (2073149591080055495121 : Int) * (1082017824976354900886306985209532996277957186648820515085759071533169 : Int) = (8910291682428356848323280570220871694526354560101950946583656561 : Int) * 10539571235970029200347797791866099663327657121 * 102662413939912932481489 := rfl
  have hBridge15 : (q11EdgeS003G004082P08LogP2 * (q11EdgeS003G004082P08LogY ^ 2)) = N3.frac (8910291682428356848323280570220871694526354560101950946583656561) (1082017824976354900886306985209532996277957186648820515085759071533169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1082017824976354900886306985209532996277957186648820515085759071533169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1082017824976354900886306985209532996277957186648820515085759071533169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8910291682428356848323280570220871694526354560101950946583656561 : Int) * 1082017824976354900886306985209532996277957186648820515085759071533169 = (8910291682428356848323280570220871694526354560101950946583656561 : Int) * 1082017824976354900886306985209532996277957186648820515085759071533169 := rfl
  have hBridge19 : (q11EdgeS003G004082P08LogP2 * (q11EdgeS003G004082P08LogY ^ 2)) = q11EdgeS003G004082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P08LogY ^ 2) 2 q11EdgeS003G004082P08LogP2 q11EdgeS003G004082P08LogP3 q11EdgeS003G004082P08LogP2_exact hBridge19
theorem q11EdgeS003G004082P08LogP4_exact : (q11EdgeS003G004082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G004082P08LogP4 := by
  have hBridge1 : q11EdgeS003G004082P08LogP4 = N3.frac (18472367557830367699212788353034638257890819986829866103104128281988425800437475138881) (111082561838086808940132359855024309994234960375971956801048400738594720435262659634942008641) := rfl
  have hBridge2 : q11EdgeS003G004082P08LogP3 = N3.frac (8910291682428356848323280570220871694526354560101950946583656561) (1082017824976354900886306985209532996277957186648820515085759071533169) := rfl
  have hBridge3 : q11EdgeS003G004082P08LogY = N3.frac (45531852489) (320409759433) := rfl
  have hInt4 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45531852489 : Int) * (45531852489 : Int) * (102662413939912932481489 : Int) = (2073149591080055495121 : Int) * 320409759433 * 320409759433 := rfl
  have hBridge8 : (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) = N3.frac (2073149591080055495121) (102662413939912932481489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P08LogY ^ 2) = (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) := pow_two q11EdgeS003G004082P08LogY
  have hBridge10 : (q11EdgeS003G004082P08LogY ^ 2) = N3.frac (2073149591080055495121) (102662413939912932481489) := hBridge9.trans hBridge8
  have hInt11 : (1082017824976354900886306985209532996277957186648820515085759071533169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (111082561838086808940132359855024309994234960375971956801048400738594720435262659634942008641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8910291682428356848323280570220871694526354560101950946583656561 : Int) * (2073149591080055495121 : Int) * (111082561838086808940132359855024309994234960375971956801048400738594720435262659634942008641 : Int) = (18472367557830367699212788353034638257890819986829866103104128281988425800437475138881 : Int) * 1082017824976354900886306985209532996277957186648820515085759071533169 * 102662413939912932481489 := rfl
  have hBridge15 : (q11EdgeS003G004082P08LogP3 * (q11EdgeS003G004082P08LogY ^ 2)) = N3.frac (18472367557830367699212788353034638257890819986829866103104128281988425800437475138881) (111082561838086808940132359855024309994234960375971956801048400738594720435262659634942008641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (111082561838086808940132359855024309994234960375971956801048400738594720435262659634942008641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (111082561838086808940132359855024309994234960375971956801048400738594720435262659634942008641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18472367557830367699212788353034638257890819986829866103104128281988425800437475138881 : Int) * 111082561838086808940132359855024309994234960375971956801048400738594720435262659634942008641 = (18472367557830367699212788353034638257890819986829866103104128281988425800437475138881 : Int) * 111082561838086808940132359855024309994234960375971956801048400738594720435262659634942008641 := rfl
  have hBridge19 : (q11EdgeS003G004082P08LogP3 * (q11EdgeS003G004082P08LogY ^ 2)) = q11EdgeS003G004082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P08LogY ^ 2) 3 q11EdgeS003G004082P08LogP3 q11EdgeS003G004082P08LogP4 q11EdgeS003G004082P08LogP3_exact hBridge19
theorem q11EdgeS003G004082P08LogP5_exact : (q11EdgeS003G004082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G004082P08LogP5 := by
  have hBridge1 : q11EdgeS003G004082P08LogP5 = N3.frac (38295981248796510173901810882753289286716476086949540777441435008289973439544481739089206158317246692899601) (11404003944927643554056474080403324206858561073350753004225210852732220749247997594174121677402486449700238210546449) := rfl
  have hBridge2 : q11EdgeS003G004082P08LogP4 = N3.frac (18472367557830367699212788353034638257890819986829866103104128281988425800437475138881) (111082561838086808940132359855024309994234960375971956801048400738594720435262659634942008641) := rfl
  have hBridge3 : q11EdgeS003G004082P08LogY = N3.frac (45531852489) (320409759433) := rfl
  have hInt4 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45531852489 : Int) * (45531852489 : Int) * (102662413939912932481489 : Int) = (2073149591080055495121 : Int) * 320409759433 * 320409759433 := rfl
  have hBridge8 : (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) = N3.frac (2073149591080055495121) (102662413939912932481489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P08LogY ^ 2) = (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) := pow_two q11EdgeS003G004082P08LogY
  have hBridge10 : (q11EdgeS003G004082P08LogY ^ 2) = N3.frac (2073149591080055495121) (102662413939912932481489) := hBridge9.trans hBridge8
  have hInt11 : (111082561838086808940132359855024309994234960375971956801048400738594720435262659634942008641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11404003944927643554056474080403324206858561073350753004225210852732220749247997594174121677402486449700238210546449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18472367557830367699212788353034638257890819986829866103104128281988425800437475138881 : Int) * (2073149591080055495121 : Int) * (11404003944927643554056474080403324206858561073350753004225210852732220749247997594174121677402486449700238210546449 : Int) = (38295981248796510173901810882753289286716476086949540777441435008289973439544481739089206158317246692899601 : Int) * 111082561838086808940132359855024309994234960375971956801048400738594720435262659634942008641 * 102662413939912932481489 := rfl
  have hBridge15 : (q11EdgeS003G004082P08LogP4 * (q11EdgeS003G004082P08LogY ^ 2)) = N3.frac (38295981248796510173901810882753289286716476086949540777441435008289973439544481739089206158317246692899601) (11404003944927643554056474080403324206858561073350753004225210852732220749247997594174121677402486449700238210546449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11404003944927643554056474080403324206858561073350753004225210852732220749247997594174121677402486449700238210546449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11404003944927643554056474080403324206858561073350753004225210852732220749247997594174121677402486449700238210546449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38295981248796510173901810882753289286716476086949540777441435008289973439544481739089206158317246692899601 : Int) * 11404003944927643554056474080403324206858561073350753004225210852732220749247997594174121677402486449700238210546449 = (38295981248796510173901810882753289286716476086949540777441435008289973439544481739089206158317246692899601 : Int) * 11404003944927643554056474080403324206858561073350753004225210852732220749247997594174121677402486449700238210546449 := rfl
  have hBridge19 : (q11EdgeS003G004082P08LogP4 * (q11EdgeS003G004082P08LogY ^ 2)) = q11EdgeS003G004082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P08LogY ^ 2) 4 q11EdgeS003G004082P08LogP4 q11EdgeS003G004082P08LogP5 q11EdgeS003G004082P08LogP4_exact hBridge19
theorem q11EdgeS003G004082P08LogP6_exact : (q11EdgeS003G004082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G004082P08LogP6 := by
  have hBridge1 : q11EdgeS003G004082P08LogP6 = N3.frac (79393297865951958049268814613087953921318264786160153321879635147371093392761902106942429305956210768221839913406768393198346721) (1170762573566561787570744003549548489990400875812379115571054374830984459127621732004216523761560769079462436728367718674301197536267182561) := rfl
  have hBridge2 : q11EdgeS003G004082P08LogP5 = N3.frac (38295981248796510173901810882753289286716476086949540777441435008289973439544481739089206158317246692899601) (11404003944927643554056474080403324206858561073350753004225210852732220749247997594174121677402486449700238210546449) := rfl
  have hBridge3 : q11EdgeS003G004082P08LogY = N3.frac (45531852489) (320409759433) := rfl
  have hInt4 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45531852489 : Int) * (45531852489 : Int) * (102662413939912932481489 : Int) = (2073149591080055495121 : Int) * 320409759433 * 320409759433 := rfl
  have hBridge8 : (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) = N3.frac (2073149591080055495121) (102662413939912932481489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P08LogY ^ 2) = (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) := pow_two q11EdgeS003G004082P08LogY
  have hBridge10 : (q11EdgeS003G004082P08LogY ^ 2) = N3.frac (2073149591080055495121) (102662413939912932481489) := hBridge9.trans hBridge8
  have hInt11 : (11404003944927643554056474080403324206858561073350753004225210852732220749247997594174121677402486449700238210546449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1170762573566561787570744003549548489990400875812379115571054374830984459127621732004216523761560769079462436728367718674301197536267182561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38295981248796510173901810882753289286716476086949540777441435008289973439544481739089206158317246692899601 : Int) * (2073149591080055495121 : Int) * (1170762573566561787570744003549548489990400875812379115571054374830984459127621732004216523761560769079462436728367718674301197536267182561 : Int) = (79393297865951958049268814613087953921318264786160153321879635147371093392761902106942429305956210768221839913406768393198346721 : Int) * 11404003944927643554056474080403324206858561073350753004225210852732220749247997594174121677402486449700238210546449 * 102662413939912932481489 := rfl
  have hBridge15 : (q11EdgeS003G004082P08LogP5 * (q11EdgeS003G004082P08LogY ^ 2)) = N3.frac (79393297865951958049268814613087953921318264786160153321879635147371093392761902106942429305956210768221839913406768393198346721) (1170762573566561787570744003549548489990400875812379115571054374830984459127621732004216523761560769079462436728367718674301197536267182561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1170762573566561787570744003549548489990400875812379115571054374830984459127621732004216523761560769079462436728367718674301197536267182561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1170762573566561787570744003549548489990400875812379115571054374830984459127621732004216523761560769079462436728367718674301197536267182561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79393297865951958049268814613087953921318264786160153321879635147371093392761902106942429305956210768221839913406768393198346721 : Int) * 1170762573566561787570744003549548489990400875812379115571054374830984459127621732004216523761560769079462436728367718674301197536267182561 = (79393297865951958049268814613087953921318264786160153321879635147371093392761902106942429305956210768221839913406768393198346721 : Int) * 1170762573566561787570744003549548489990400875812379115571054374830984459127621732004216523761560769079462436728367718674301197536267182561 := rfl
  have hBridge19 : (q11EdgeS003G004082P08LogP5 * (q11EdgeS003G004082P08LogY ^ 2)) = q11EdgeS003G004082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P08LogY ^ 2) 5 q11EdgeS003G004082P08LogP5 q11EdgeS003G004082P08LogP6 q11EdgeS003G004082P08LogP5_exact hBridge19
def q11EdgeS003G004082P08LogPositive : QI := ⟨((314621696527 : Rat) / 1099511627776), ((78655424143 : Rat) / 274877906944)⟩
theorem q11EdgeS003G004082P08LogPositive_exact : logPos q11EdgeS003G004082P08LogArgument q11EdgeS003G004082P08LogK = q11EdgeS003G004082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G004082P08LogArgument q11EdgeS003G004082P08LogK q11EdgeS003G004082P08LogDown q11EdgeS003G004082P08LogUp q11EdgeS003G004082P08LogY q11EdgeS003G004082P08LogH0 q11EdgeS003G004082P08LogP6 q11EdgeS003G004082P08LogPositive
    q11EdgeS003G004082P08LogDown_exact q11EdgeS003G004082P08LogUp_exact q11EdgeS003G004082P08LogY_exact q11EdgeS003G004082P08LogH0_exact q11EdgeS003G004082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P08LogDown = N3.frac (182970805961) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G004082P08LogUp = N3.frac (1463766447689) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G004082P08LogY = N3.frac (45531852489) (320409759433) := rfl
  have hBridge7 : q11EdgeS003G004082P08LogH0 = N3.frac (4420458833437455202937908844217710011039138866188187759982219283864964887641758053496315663037073155741827487991621068) (4390541518797142768311742520955279819640546013240039906626706178301904988460479073757036845799957283134591711060382865) := rfl
  have hBridge8 : q11EdgeS003G004082P08LogP6 = N3.frac (79393297865951958049268814613087953921318264786160153321879635147371093392761902106942429305956210768221839913406768393198346721) (1170762573566561787570744003549548489990400875812379115571054374830984459127621732004216523761560769079462436728367718674301197536267182561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (182970805961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182970805960 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G004082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (320409759433 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320409759432 rfl
  have hInt15 : (0 : Int) * 320409759433 ≤ (45531852489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45531852489 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G004082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4390541518797142768311742520955279819640546013240039906626706178301904988460479073757036845799957283134591711060382865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1406772351818390961922521076688318168362226976635008419365582709122888181798244741050422839253681429530830798301533119111525315545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45531852489 : Int) * (4420458833437455202937908844217710011039138866188187759982219283864964887641758053496315663037073155741827487991621068 : Int) * (1406772351818390961922521076688318168362226976635008419365582709122888181798244741050422839253681429530830798301533119111525315545 : Int) = (201271679537771231107714424921049252824012632460867274801745745695790799059268986768422015474384244665538612550519909336160638252 : Int) * 320409759433 * 4390541518797142768311742520955279819640546013240039906626706178301904988460479073757036845799957283134591711060382865 := rfl
  have hBridge21 : (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogH0) = N3.frac (201271679537771231107714424921049252824012632460867274801745745695790799059268986768422015474384244665538612550519909336160638252) (1406772351818390961922521076688318168362226976635008419365582709122888181798244741050422839253681429530830798301533119111525315545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1406772351818390961922521076688318168362226976635008419365582709122888181798244741050422839253681429530830798301533119111525315545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1406772351818390961922521076688318168362226976635008419365582709122888181798244741050422839253681429530830798301533119111525315545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (201271679537771231107714424921049252824012632460867274801745745695790799059268986768422015474384244665538612550519909336160638252 : Int) * (1406772351818390961922521076688318168362226976635008419365582709122888181798244741050422839253681429530830798301533119111525315545 : Int) = (402543359075542462215428849842098505648025264921734549603491491391581598118537973536844030948768489331077225101039818672321276504 : Int) * 1 * 1406772351818390961922521076688318168362226976635008419365582709122888181798244741050422839253681429530830798301533119111525315545 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogH0)) = N3.frac (402543359075542462215428849842098505648025264921734549603491491391581598118537973536844030948768489331077225101039818672321276504) (1406772351818390961922521076688318168362226976635008419365582709122888181798244741050422839253681429530830798301533119111525315545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1170762573566561787570744003549548489990400875812379115571054374830984459127621732004216523761560769079462436728367718674301197536267182561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (375123754549622027168472535646138129773592753098276900863514836657757940583642900196893813320085214273361024213096284307195868381979180257182702847913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45531852489 : Int) * (79393297865951958049268814613087953921318264786160153321879635147371093392761902106942429305956210768221839913406768393198346721 : Int) * (375123754549622027168472535646138129773592753098276900863514836657757940583642900196893813320085214273361024213096284307195868381979180257182702847913 : Int) = (3614923927047763049460023861271008326728292344664887229781446883743240400501877467032360993974108837792070183765409511933294673819248838569 : Int) * 320409759433 * 1170762573566561787570744003549548489990400875812379115571054374830984459127621732004216523761560769079462436728367718674301197536267182561 := rfl
  have hBridge31 : (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogP6) = N3.frac (3614923927047763049460023861271008326728292344664887229781446883743240400501877467032360993974108837792070183765409511933294673819248838569) (375123754549622027168472535646138129773592753098276900863514836657757940583642900196893813320085214273361024213096284307195868381979180257182702847913) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (320409759433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (45531852489 : Int) * (45531852489 : Int) * (102662413939912932481489 : Int) = (2073149591080055495121 : Int) * 320409759433 * 320409759433 := rfl
  have hBridge36 : (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) = N3.frac (2073149591080055495121) (102662413939912932481489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G004082P08LogY ^ 2) = (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogY) := pow_two q11EdgeS003G004082P08LogY
  have hBridge38 : (q11EdgeS003G004082P08LogY ^ 2) = N3.frac (2073149591080055495121) (102662413939912932481489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 102662413939912932481489 - (2073149591080055495121 : Int) * 1) * (102662413939912932481489 : Int) = (100589264348832876986368 : Int) * 1 * 102662413939912932481489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G004082P08LogY ^ 2)) = N3.frac (100589264348832876986368) (102662413939912932481489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (375123754549622027168472535646138129773592753098276900863514836657757940583642900196893813320085214273361024213096284307195868381979180257182702847913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (102662413939912932481489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (367548560975816766944744935550149752298130775647822219878636881409942088813982448076234169261775202754142849531662204798490627054674984623810025619456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (100589264348832876986368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3614923927047763049460023861271008326728292344664887229781446883743240400501877467032360993974108837792070183765409511933294673819248838569 : Int) * 102662413939912932481489 * (367548560975816766944744935550149752298130775647822219878636881409942088813982448076234169261775202754142849531662204798490627054674984623810025619456 : Int) = (3614923927047763049460023861271008326728292344664887229781446883743240400501877467032360993974108837792070183765409511933294673819248838569 : Int) * 375123754549622027168472535646138129773592753098276900863514836657757940583642900196893813320085214273361024213096284307195868381979180257182702847913 * (100589264348832876986368 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogP6) / ((1 : Rat) - (q11EdgeS003G004082P08LogY ^ 2))) = N3.frac (3614923927047763049460023861271008326728292344664887229781446883743240400501877467032360993974108837792070183765409511933294673819248838569) (367548560975816766944744935550149752298130775647822219878636881409942088813982448076234169261775202754142849531662204798490627054674984623810025619456) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (367548560975816766944744935550149752298130775647822219878636881409942088813982448076234169261775202754142849531662204798490627054674984623810025619456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (183774280487908383472372467775074876149065387823911109939318440704971044406991224038117084630887601377071424765831102399245313527337492311905012809728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3614923927047763049460023861271008326728292344664887229781446883743240400501877467032360993974108837792070183765409511933294673819248838569 : Int) * (183774280487908383472372467775074876149065387823911109939318440704971044406991224038117084630887601377071424765831102399245313527337492311905012809728 : Int) = (3614923927047763049460023861271008326728292344664887229781446883743240400501877467032360993974108837792070183765409511933294673819248838569 : Int) * 1 * 367548560975816766944744935550149752298130775647822219878636881409942088813982448076234169261775202754142849531662204798490627054674984623810025619456 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogP6) / ((1 : Rat) - (q11EdgeS003G004082P08LogY ^ 2)))) = N3.frac (3614923927047763049460023861271008326728292344664887229781446883743240400501877467032360993974108837792070183765409511933294673819248838569) (183774280487908383472372467775074876149065387823911109939318440704971044406991224038117084630887601377071424765831102399245313527337492311905012809728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G004082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G004082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G004082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G004082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1463766447689 : Int) * 137438953472 - (182970805961 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS003G004082P08LogUp - q11EdgeS003G004082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1463766447688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (182970805961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1463766447688 : Int) = (1 : Int) * 1099511627776 * (182970805961 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G004082P08LogUp - q11EdgeS003G004082P08LogDown) / q11EdgeS003G004082P08LogDown) = N3.frac (1) (1463766447688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1406772351818390961922521076688318168362226976635008419365582709122888181798244741050422839253681429530830798301533119111525315545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (183774280487908383472372467775074876149065387823911109939318440704971044406991224038117084630887601377071424765831102399245313527337492311905012809728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((402543359075542462215428849842098505648025264921734549603491491391581598118537973536844030948768489331077225101039818672321276504 : Int) * 183774280487908383472372467775074876149065387823911109939318440704971044406991224038117084630887601377071424765831102399245313527337492311905012809728 - (3614923927047763049460023861271008326728292344664887229781446883743240400501877467032360993974108837792070183765409511933294673819248838569 : Int) * 1406772351818390961922521076688318168362226976635008419365582709122888181798244741050422839253681429530830798301533119111525315545) * (70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 : Int) = (20245770177566701654624543130626515579877759700927713272468350069740937728578285423516760151685092621863270252692944424026989978667996250110458380499671 : Int) * 1406772351818390961922521076688318168362226976635008419365582709122888181798244741050422839253681429530830798301533119111525315545 * 183774280487908383472372467775074876149065387823911109939318440704971044406991224038117084630887601377071424765831102399245313527337492311905012809728 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogP6) / ((1 : Rat) - (q11EdgeS003G004082P08LogY ^ 2))))) = N3.frac (20245770177566701654624543130626515579877759700927713272468350069740937728578285423516760151685092621863270252692944424026989978667996250110458380499671) (70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G004082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((20245770177566701654624543130626515579877759700927713272468350069740937728578285423516760151685092621863270252692944424026989978667996250110458380499671 : Int) * 1 + (0 : Int) * 70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280) * (70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 : Int) = (20245770177566701654624543130626515579877759700927713272468350069740937728578285423516760151685092621863270252692944424026989978667996250110458380499671 : Int) * 70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogP6) / ((1 : Rat) - (q11EdgeS003G004082P08LogY ^ 2))))) + ((q11EdgeS003G004082P08LogK : Rat) * L2.lo)) = N3.frac (20245770177566701654624543130626515579877759700927713272468350069740937728578285423516760151685092621863270252692944424026989978667996250110458380499671) (70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1406772351818390961922521076688318168362226976635008419365582709122888181798244741050422839253681429530830798301533119111525315545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (183774280487908383472372467775074876149065387823911109939318440704971044406991224038117084630887601377071424765831102399245313527337492311905012809728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((402543359075542462215428849842098505648025264921734549603491491391581598118537973536844030948768489331077225101039818672321276504 : Int) * 183774280487908383472372467775074876149065387823911109939318440704971044406991224038117084630887601377071424765831102399245313527337492311905012809728 + (3614923927047763049460023861271008326728292344664887229781446883743240400501877467032360993974108837792070183765409511933294673819248838569 : Int) * 1406772351818390961922521076688318168362226976635008419365582709122888181798244741050422839253681429530830798301533119111525315545) * (70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 : Int) = (20245770180350193078451320678710733953056436112508498377860313236672651829060580531903205801300010587223334057792838465526355302856633148951279986197801 : Int) * 1406772351818390961922521076688318168362226976635008419365582709122888181798244741050422839253681429530830798301533119111525315545 * 183774280487908383472372467775074876149065387823911109939318440704971044406991224038117084630887601377071424765831102399245313527337492311905012809728 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogP6) / ((1 : Rat) - (q11EdgeS003G004082P08LogY ^ 2))))) = N3.frac (20245770180350193078451320678710733953056436112508498377860313236672651829060580531903205801300010587223334057792838465526355302856633148951279986197801) (70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1463766447688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((20245770180350193078451320678710733953056436112508498377860313236672651829060580531903205801300010587223334057792838465526355302856633148951279986197801 : Int) * 1463766447688 + (1 : Int) * 70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280) * (70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 : Int) = (20245770180398529408403136641213127627538412388655365471831323774991530475489907616590312710364135025475862272092338040745672559602592139406814829528361 : Int) * 70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 * 1463766447688 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogP6) / ((1 : Rat) - (q11EdgeS003G004082P08LogY ^ 2))))) + ((q11EdgeS003G004082P08LogUp - q11EdgeS003G004082P08LogDown) / q11EdgeS003G004082P08LogDown)) = N3.frac (20245770180398529408403136641213127627538412388655365471831323774991530475489907616590312710364135025475862272092338040745672559602592139406814829528361) (70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G004082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((20245770180398529408403136641213127627538412388655365471831323774991530475489907616590312710364135025475862272092338040745672559602592139406814829528361 : Int) * 1 + (0 : Int) * 70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280) * (70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 : Int) = (20245770180398529408403136641213127627538412388655365471831323774991530475489907616590312710364135025475862272092338040745672559602592139406814829528361 : Int) * 70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogP6) / ((1 : Rat) - (q11EdgeS003G004082P08LogY ^ 2))))) + ((q11EdgeS003G004082P08LogUp - q11EdgeS003G004082P08LogDown) / q11EdgeS003G004082P08LogDown)) + ((q11EdgeS003G004082P08LogK : Rat) * L2.hi)) = N3.frac (20245770180398529408403136641213127627538412388655365471831323774991530475489907616590312710364135025475862272092338040745672559602592139406814829528361) (70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (314621696527 : Int) * 70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 ≤ (20245770177566701654624543130626515579877759700927713272468350069740937728578285423516760151685092621863270252692944424026989978667996250110458380499671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38382461729377453335196731226176187760767931483563153494577673184388757166041265522307386543205378653670493044828575229284469816044904497862229817819136 rfl
  have hInt114 : (20245770177566701654624543130626515579877759700927713272468350069740937728578285423516760151685092621863270252692944424026989978667996250110458380499671 : Int) * 1099511627776 < ((314621696527 : Int)+1) * 70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32370636258467274301666668867227639556622242828642623832059926487025094930650355732367691039686347876502005490016399194424975891980030042221200113926143 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogP6) / ((1 : Rat) - (q11EdgeS003G004082P08LogY ^ 2))))) + ((q11EdgeS003G004082P08LogK : Rat) * L2.lo))) = N3.frac (314621696527) 1099511627776 := root129_rdn_cert (314621696527 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((314621696572 : Int)-1) * 70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 < (20245770180398529408403136641213127627538412388655365471831323774991530475489907616590312710364135025475862272092338040745672559602592139406814829528361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38873693402564522842123228272784515345620550034878640046488556787836179230638656604887642428978045466494802897352233019723248295942959271641428845920255 rfl
  have hInt118 : (20245770180398529408403136641213127627538412388655365471831323774991530475489907616590312710364135025475862272092338040745672559602592139406814829528361 : Int) * 1099511627776 ≤ (314621696572 : Int) * 70753097987844727636863400093403827317390174312205777326637599671413852096691621254675077582891726530172498534844974423709445708024934540083429931745280 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31879404585280204794740171820619311971769624277327137280149042883577672866052964649787435153913681063677695637492741403986197412081975268442001085825024 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogP6) / ((1 : Rat) - (q11EdgeS003G004082P08LogY ^ 2))))) + ((q11EdgeS003G004082P08LogUp - q11EdgeS003G004082P08LogDown) / q11EdgeS003G004082P08LogDown)) + ((q11EdgeS003G004082P08LogK : Rat) * L2.hi))) = N3.frac (314621696572) 1099511627776 := root129_rup_cert (314621696572 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G004082P08LogPositive.lo = N3.frac (314621696527) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G004082P08LogPositive.hi = N3.frac (78655424143) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (314621696527 : Int) * 1099511627776 = (314621696527 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogP6) / ((1 : Rat) - (q11EdgeS003G004082P08LogY ^ 2))))) + ((q11EdgeS003G004082P08LogK : Rat) * L2.lo))) = q11EdgeS003G004082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (314621696572 : Int) * 274877906944 = (78655424143 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082P08LogY * q11EdgeS003G004082P08LogP6) / ((1 : Rat) - (q11EdgeS003G004082P08LogY ^ 2))))) + ((q11EdgeS003G004082P08LogUp - q11EdgeS003G004082P08LogDown) / q11EdgeS003G004082P08LogDown)) + ((q11EdgeS003G004082P08LogK : Rat) * L2.hi))) = q11EdgeS003G004082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G004082P08LogValue : QI := ⟨((314621696527 : Rat) / 1099511627776), ((78655424143 : Rat) / 274877906944)⟩
theorem q11EdgeS003G004082P08LogValue_exact : logI q11EdgeS003G004082P08LogArgument = q11EdgeS003G004082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G004082P08LogArgument q11EdgeS003G004082P08LogK q11EdgeS003G004082P08LogPositive q11EdgeS003G004082P08LogValue q11EdgeS003G004082P08LogK_exact q11EdgeS003G004082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P08LogArgument = N3.frac (2118479146755751241110952376644169946500481) (1591300619533030512853638941169162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1591300619533030512853638941169162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1591300619533030512853638941169162024999999 rfl
  have hInt7 : (0 : Int) * 1591300619533030512853638941169162025000000 < (2118479146755751241110952376644169946500481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2118479146755751241110952376644169946500480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G004082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082P08LogPositive.lo = N3.frac (314621696527) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G004082P08LogPositive.hi = N3.frac (78655424143) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G004082P08LogValue.lo = N3.frac (314621696527) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G004082P08LogValue.hi = N3.frac (78655424143) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (314621696527 : Int) * 1099511627776 = (314621696527 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G004082P08LogPositive.lo = q11EdgeS003G004082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (78655424143 : Int) * 274877906944 = (78655424143 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G004082P08LogPositive.hi = q11EdgeS003G004082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G004082P08AtanMagnitude : Rat := ((1429443003387094352191 : Rat) / 274174847175000000000)
def q11EdgeS003G004082P08AtanReduced : Rat := ((274174847175000000000 : Rat) / 1429443003387094352191)
def q11EdgeS003G004082P08AtanRatio : Rat := ((-332743614687094352191 : Rat) / 5991946860723377408764)
def q11EdgeS003G004082P08AtanDown : Rat := ((-61057863483 : Rat) / 1099511627776)
def q11EdgeS003G004082P08AtanUp : Rat := ((-30528931741 : Rat) / 549755813888)
def q11EdgeS003G004082P08AtanIndex : Nat := 1
theorem q11EdgeS003G004082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G004082P08AtanArgument = q11EdgeS003G004082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G004082P08AtanArgument = N3.frac (1429443003387094352191) (274174847175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt5 : (0 : Int) * 274174847175000000000 ≤ (1429443003387094352191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1429443003387094352191 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G004082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G004082P08AtanMagnitude = N3.frac (1429443003387094352191) (274174847175000000000) := rfl
  have hInt8 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1429443003387094352191 : Int) * 274174847175000000000 = (1429443003387094352191 : Int) * 274174847175000000000 := rfl
  have hBridge11 : q11EdgeS003G004082P08AtanArgument = q11EdgeS003G004082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G004082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G004082P08AtanMagnitude = q11EdgeS003G004082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G004082P08AtanMagnitude = N3.frac (1429443003387094352191) (274174847175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt5 : (1 : Int) * 274174847175000000000 < (1429443003387094352191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1155268156212094352190 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G004082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1429443003387094352191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1429443003387094352191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 274174847175000000000 * (1429443003387094352191 : Int) = (274174847175000000000 : Int) * 1 * (1429443003387094352191 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G004082P08AtanMagnitude) = N3.frac (274174847175000000000) (1429443003387094352191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G004082P08AtanReduced = N3.frac (274174847175000000000) (1429443003387094352191) := rfl
  have hInt14 : (1429443003387094352191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1429443003387094352191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (274174847175000000000 : Int) * 1429443003387094352191 = (274174847175000000000 : Int) * 1429443003387094352191 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G004082P08AtanMagnitude) = q11EdgeS003G004082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G004082P08AtanIndex_exact : atIdx q11EdgeS003G004082P08AtanReduced = q11EdgeS003G004082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G004082P08AtanReduced = N3.frac (274174847175000000000) (1429443003387094352191) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1429443003387094352191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1429443003387094352190 rfl
  have hInt12 : (1 : Int) * 1429443003387094352191 ≤ (274174847175000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 763955774012905647809 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G004082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1429443003387094352191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1429443003387094352190 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (274174847175000000000 : Int) * 8 < (3 : Int) * 1429443003387094352191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2094930232761283056572 rfl
  have hBridge25 : q11EdgeS003G004082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G004082P08AtanIndex]
theorem q11EdgeS003G004082P08AtanRatio_exact : (q11EdgeS003G004082P08AtanReduced - (q11EdgeS003G004082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G004082P08AtanReduced * ((q11EdgeS003G004082P08AtanIndex : Rat) / 4)) = q11EdgeS003G004082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G004082P08AtanReduced = N3.frac (274174847175000000000) (1429443003387094352191) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G004082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G004082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G004082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G004082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1429443003387094352191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5717772013548377408764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((274174847175000000000 : Int) * 4 - (1 : Int) * 1429443003387094352191) * (5717772013548377408764 : Int) = (-332743614687094352191 : Int) * 1429443003387094352191 * 4 := rfl
  have hBridge16 : (q11EdgeS003G004082P08AtanReduced - ((q11EdgeS003G004082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-332743614687094352191) (5717772013548377408764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1429443003387094352191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1429443003387094352191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (274174847175000000000 : Int) * (1 : Int) * (1429443003387094352191 : Int) = (68543711793750000000 : Int) * 1429443003387094352191 * 4 := rfl
  have hBridge22 : (q11EdgeS003G004082P08AtanReduced * ((q11EdgeS003G004082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (68543711793750000000) (1429443003387094352191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1429443003387094352191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1429443003387094352191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1429443003387094352191 + (68543711793750000000 : Int) * 1) * (1429443003387094352191 : Int) = (1497986715180844352191 : Int) * 1 * 1429443003387094352191 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G004082P08AtanReduced * ((q11EdgeS003G004082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1497986715180844352191) (1429443003387094352191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5717772013548377408764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1429443003387094352191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5991946860723377408764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1497986715180844352191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-332743614687094352191 : Int) * 1429443003387094352191 * (5991946860723377408764 : Int) = (-332743614687094352191 : Int) * 5717772013548377408764 * (1497986715180844352191 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082P08AtanReduced - ((q11EdgeS003G004082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082P08AtanReduced * ((q11EdgeS003G004082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-332743614687094352191) (5991946860723377408764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G004082P08AtanRatio = N3.frac (-332743614687094352191) (5991946860723377408764) := rfl
  have hInt35 : (5991946860723377408764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5991946860723377408764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-332743614687094352191 : Int) * 5991946860723377408764 = (-332743614687094352191 : Int) * 5991946860723377408764 := rfl
  have hBridge38 : ((q11EdgeS003G004082P08AtanReduced - ((q11EdgeS003G004082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082P08AtanReduced * ((q11EdgeS003G004082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G004082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G004082P08AtanDown_exact : rdn q11EdgeS003G004082P08AtanRatio = q11EdgeS003G004082P08AtanDown := by
  have hBridge1 : q11EdgeS003G004082P08AtanRatio = N3.frac (-332743614687094352191) (5991946860723377408764) := rfl
  have hInt2 : 0 < (5991946860723377408764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-61057863483 : Int) * 5991946860723377408764 ≤ (-332743614687094352191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2761140373775957707796 rfl
  have hInt4 : (-332743614687094352191 : Int) * 1099511627776 < ((-61057863483 : Int)+1) * 5991946860723377408764 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3230806486947419700967 rfl
  have hBridge5 : (rdn q11EdgeS003G004082P08AtanRatio) = N3.frac (-61057863483) 1099511627776 := root129_rdn_cert (-61057863483 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082P08AtanDown = N3.frac (-61057863483) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-61057863483 : Int) * 1099511627776 = (-61057863483 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G004082P08AtanRatio) = q11EdgeS003G004082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G004082P08AtanUp_exact : rup q11EdgeS003G004082P08AtanRatio = q11EdgeS003G004082P08AtanUp := by
  have hBridge1 : q11EdgeS003G004082P08AtanRatio = N3.frac (-332743614687094352191) (5991946860723377408764) := rfl
  have hInt2 : 0 < (5991946860723377408764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-61057863482 : Int)-1) * 5991946860723377408764 < (-332743614687094352191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2761140373775957707795 rfl
  have hInt4 : (-332743614687094352191 : Int) * 1099511627776 ≤ (-61057863482 : Int) * 5991946860723377408764 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3230806486947419700968 rfl
  have hBridge5 : (rup q11EdgeS003G004082P08AtanRatio) = N3.frac (-61057863482) 1099511627776 := root129_rup_cert (-61057863482 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082P08AtanUp = N3.frac (-30528931741) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-61057863482 : Int) * 549755813888 = (-30528931741 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G004082P08AtanRatio) = q11EdgeS003G004082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G004082P08AtanH0 : Rat := ((993146159411223916620618052755418701806567732413454813079606793788767378321174165524601593320850915503842186241367678908277 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G004082P08AtanH1 : Rat := ((820836774650901787248734919165000706363698072332309519738316848498664575933712377199578101319194441 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G004082P08AtanH2 : Rat := ((135748269599923388455045051705202980226253666279739131833683633050253810757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G004082P08AtanH3 : Rat := ((16038055828021508805869295574640046774491698835991 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G004082P08AtanH4 : Rat := ((13264631451522942937746335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G004082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082P08AtanP1 : Rat := ((3728062693108664891289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G004082P08AtanP2 : Rat := ((13898451443748631303518651221152850188081521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G004082P08AtanP3 : Rat := ((51814298319421534147680233366498229834935233245736434682934770569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G004082P08AtanP4 : Rat := ((193166952534238413890887986912699120528466271774307476987284210208370838344358541673441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G004082P08AtanP5 : Rat := ((720138509284386501891872916946966969781630056976386316519508550595880186678375807415128694713996042403555449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G004082P08AtanP6 : Rat := ((2684721510334009217920275717980214382898798863690724786782623329295663384951735714114768783676887510339381968868322744132668583761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G004082P08AtanH6_exact : hsum (-q11EdgeS003G004082P08AtanDown ^ 2) 6 0 = q11EdgeS003G004082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G004082P08AtanDown = N3.frac (-61057863483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61057863483 : Int) * (-61057863483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3728062693108664891289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P08AtanDown ^ 2) = (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) := pow_two q11EdgeS003G004082P08AtanDown
  have hBridge8 : (q11EdgeS003G004082P08AtanDown ^ 2) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P08AtanDown ^ 2)) = N3.frac (-3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G004082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G004082P08AtanH5_exact : hsum (-q11EdgeS003G004082P08AtanDown ^ 2) 5 1 = q11EdgeS003G004082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G004082P08AtanDown = N3.frac (-61057863483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61057863483 : Int) * (-61057863483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3728062693108664891289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P08AtanDown ^ 2) = (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) := pow_two q11EdgeS003G004082P08AtanDown
  have hBridge8 : (q11EdgeS003G004082P08AtanDown ^ 2) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P08AtanDown ^ 2)) = N3.frac (-3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3728062693108664891289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P08AtanDown ^ 2)) * q11EdgeS003G004082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082P08AtanDown ^ 2)) * q11EdgeS003G004082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082P08AtanDown ^ 2)) * q11EdgeS003G004082P08AtanH6)) = q11EdgeS003G004082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P08AtanDown ^ 2) 5 0 q11EdgeS003G004082P08AtanH6 q11EdgeS003G004082P08AtanH5 q11EdgeS003G004082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e61ea4985eedc000 : q11EdgeS003G004082P08AtanH4 = N3.frac (13264631451522942937746335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P08AtanH4_exact : hsum (-q11EdgeS003G004082P08AtanDown ^ 2) 4 2 = q11EdgeS003G004082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G004082P08AtanDown = N3.frac (-61057863483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61057863483 : Int) * (-61057863483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3728062693108664891289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P08AtanDown ^ 2) = (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) := pow_two q11EdgeS003G004082P08AtanDown
  have hBridge8 : (q11EdgeS003G004082P08AtanDown ^ 2) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P08AtanDown ^ 2)) = N3.frac (-3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P08AtanH4 = N3.frac (13264631451522942937746335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e61ea4985eedc000
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3728062693108664891289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3728062693108664891289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P08AtanDown ^ 2)) * q11EdgeS003G004082P08AtanH5) = N3.frac (-3728062693108664891289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3728062693108664891289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13264631451522942937746335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082P08AtanDown ^ 2)) * q11EdgeS003G004082P08AtanH5)) = N3.frac (13264631451522942937746335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13264631451522942937746335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13264631451522942937746335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082P08AtanDown ^ 2)) * q11EdgeS003G004082P08AtanH5)) = q11EdgeS003G004082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P08AtanDown ^ 2) 4 1 q11EdgeS003G004082P08AtanH5 q11EdgeS003G004082P08AtanH4 q11EdgeS003G004082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7561f2353b6b64e9 : q11EdgeS003G004082P08AtanH3 = N3.frac (16038055828021508805869295574640046774491698835991) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P08AtanH3_exact : hsum (-q11EdgeS003G004082P08AtanDown ^ 2) 3 3 = q11EdgeS003G004082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G004082P08AtanDown = N3.frac (-61057863483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61057863483 : Int) * (-61057863483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3728062693108664891289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P08AtanDown ^ 2) = (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) := pow_two q11EdgeS003G004082P08AtanDown
  have hBridge8 : (q11EdgeS003G004082P08AtanDown ^ 2) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P08AtanDown ^ 2)) = N3.frac (-3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P08AtanH3 = N3.frac (16038055828021508805869295574640046774491698835991) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7561f2353b6b64e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P08AtanH4 = N3.frac (13264631451522942937746335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e61ea4985eedc000
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3728062693108664891289 : Int) * (13264631451522942937746335 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-5494597516917613481605369319866634531937019535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P08AtanDown ^ 2)) * q11EdgeS003G004082P08AtanH4) = N3.frac (-5494597516917613481605369319866634531937019535) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-5494597516917613481605369319866634531937019535 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16038055828021508805869295574640046774491698835991 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082P08AtanDown ^ 2)) * q11EdgeS003G004082P08AtanH4)) = N3.frac (16038055828021508805869295574640046774491698835991) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16038055828021508805869295574640046774491698835991 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16038055828021508805869295574640046774491698835991 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082P08AtanDown ^ 2)) * q11EdgeS003G004082P08AtanH4)) = q11EdgeS003G004082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P08AtanDown ^ 2) 3 2 q11EdgeS003G004082P08AtanH4 q11EdgeS003G004082P08AtanH3 q11EdgeS003G004082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_35e2ce19085ee0bc : q11EdgeS003G004082P08AtanH2 = N3.frac (135748269599923388455045051705202980226253666279739131833683633050253810757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P08AtanH2_exact : hsum (-q11EdgeS003G004082P08AtanDown ^ 2) 2 4 = q11EdgeS003G004082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G004082P08AtanDown = N3.frac (-61057863483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61057863483 : Int) * (-61057863483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3728062693108664891289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P08AtanDown ^ 2) = (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) := pow_two q11EdgeS003G004082P08AtanDown
  have hBridge8 : (q11EdgeS003G004082P08AtanDown ^ 2) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P08AtanDown ^ 2)) = N3.frac (-3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P08AtanH2 = N3.frac (135748269599923388455045051705202980226253666279739131833683633050253810757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35e2ce19085ee0bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P08AtanH3 = N3.frac (16038055828021508805869295574640046774491698835991) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7561f2353b6b64e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3728062693108664891289 : Int) * (16038055828021508805869295574640046774491698835991 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-59790877602440984573771170400349098492518755936705588336008889855582399 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P08AtanDown ^ 2)) * q11EdgeS003G004082P08AtanH3) = N3.frac (-59790877602440984573771170400349098492518755936705588336008889855582399) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-59790877602440984573771170400349098492518755936705588336008889855582399 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135748269599923388455045051705202980226253666279739131833683633050253810757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082P08AtanDown ^ 2)) * q11EdgeS003G004082P08AtanH3)) = N3.frac (135748269599923388455045051705202980226253666279739131833683633050253810757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135748269599923388455045051705202980226253666279739131833683633050253810757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135748269599923388455045051705202980226253666279739131833683633050253810757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082P08AtanDown ^ 2)) * q11EdgeS003G004082P08AtanH3)) = q11EdgeS003G004082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P08AtanDown ^ 2) 2 3 q11EdgeS003G004082P08AtanH3 q11EdgeS003G004082P08AtanH2 q11EdgeS003G004082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_191d89b16fbd849e : q11EdgeS003G004082P08AtanH1 = N3.frac (820836774650901787248734919165000706363698072332309519738316848498664575933712377199578101319194441) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P08AtanH1_exact : hsum (-q11EdgeS003G004082P08AtanDown ^ 2) 1 5 = q11EdgeS003G004082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G004082P08AtanDown = N3.frac (-61057863483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61057863483 : Int) * (-61057863483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3728062693108664891289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P08AtanDown ^ 2) = (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) := pow_two q11EdgeS003G004082P08AtanDown
  have hBridge8 : (q11EdgeS003G004082P08AtanDown ^ 2) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P08AtanDown ^ 2)) = N3.frac (-3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P08AtanH1 = N3.frac (820836774650901787248734919165000706363698072332309519738316848498664575933712377199578101319194441) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_191d89b16fbd849e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P08AtanH2 = N3.frac (135748269599923388455045051705202980226253666279739131833683633050253810757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35e2ce19085ee0bc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3728062693108664891289 : Int) * (135748269599923388455045051705202980226253666279739131833683633050253810757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-506078059549531491116145903425619252781056258333932230431390170963339497278078186420767383795773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P08AtanDown ^ 2)) * q11EdgeS003G004082P08AtanH2) = N3.frac (-506078059549531491116145903425619252781056258333932230431390170963339497278078186420767383795773) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-506078059549531491116145903425619252781056258333932230431390170963339497278078186420767383795773 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820836774650901787248734919165000706363698072332309519738316848498664575933712377199578101319194441 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082P08AtanDown ^ 2)) * q11EdgeS003G004082P08AtanH2)) = N3.frac (820836774650901787248734919165000706363698072332309519738316848498664575933712377199578101319194441) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820836774650901787248734919165000706363698072332309519738316848498664575933712377199578101319194441 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820836774650901787248734919165000706363698072332309519738316848498664575933712377199578101319194441 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082P08AtanDown ^ 2)) * q11EdgeS003G004082P08AtanH2)) = q11EdgeS003G004082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P08AtanDown ^ 2) 1 4 q11EdgeS003G004082P08AtanH2 q11EdgeS003G004082P08AtanH1 q11EdgeS003G004082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b1c75a616baa34e9 : q11EdgeS003G004082P08AtanH0 = N3.frac (993146159411223916620618052755418701806567732413454813079606793788767378321174165524601593320850915503842186241367678908277) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P08AtanH0_exact : hsum (-q11EdgeS003G004082P08AtanDown ^ 2) 0 6 = q11EdgeS003G004082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G004082P08AtanDown = N3.frac (-61057863483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61057863483 : Int) * (-61057863483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3728062693108664891289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P08AtanDown ^ 2) = (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) := pow_two q11EdgeS003G004082P08AtanDown
  have hBridge8 : (q11EdgeS003G004082P08AtanDown ^ 2) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P08AtanDown ^ 2)) = N3.frac (-3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P08AtanH0 = N3.frac (993146159411223916620618052755418701806567732413454813079606793788767378321174165524601593320850915503842186241367678908277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1c75a616baa34e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P08AtanH1 = N3.frac (820836774650901787248734919165000706363698072332309519738316848498664575933712377199578101319194441) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_191d89b16fbd849e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3728062693108664891289 : Int) * (820836774650901787248734919165000706363698072332309519738316848498664575933712377199578101319194441 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1020043652235890396910828465740869810368997825796239360197058479381956155309694407811867692002149598980534968140106041483 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P08AtanDown ^ 2)) * q11EdgeS003G004082P08AtanH1) = N3.frac (-1020043652235890396910828465740869810368997825796239360197058479381956155309694407811867692002149598980534968140106041483) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1020043652235890396910828465740869810368997825796239360197058479381956155309694407811867692002149598980534968140106041483 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993146159411223916620618052755418701806567732413454813079606793788767378321174165524601593320850915503842186241367678908277 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082P08AtanDown ^ 2)) * q11EdgeS003G004082P08AtanH1)) = N3.frac (993146159411223916620618052755418701806567732413454813079606793788767378321174165524601593320850915503842186241367678908277) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993146159411223916620618052755418701806567732413454813079606793788767378321174165524601593320850915503842186241367678908277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993146159411223916620618052755418701806567732413454813079606793788767378321174165524601593320850915503842186241367678908277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082P08AtanDown ^ 2)) * q11EdgeS003G004082P08AtanH1)) = q11EdgeS003G004082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P08AtanDown ^ 2) 0 5 q11EdgeS003G004082P08AtanH1 q11EdgeS003G004082P08AtanH0 q11EdgeS003G004082P08AtanH1_exact hBridge33
theorem q11EdgeS003G004082P08AtanP0_exact : (q11EdgeS003G004082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G004082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G004082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a2ec386839611893 : q11EdgeS003G004082P08AtanP1 = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P08AtanP1_exact : (q11EdgeS003G004082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G004082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G004082P08AtanP1 = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a2ec386839611893
  have hBridge2 : q11EdgeS003G004082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082P08AtanDown = N3.frac (-61057863483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61057863483 : Int) * (-61057863483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3728062693108664891289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P08AtanDown ^ 2) = (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) := pow_two q11EdgeS003G004082P08AtanDown
  have hBridge10 : (q11EdgeS003G004082P08AtanDown ^ 2) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3728062693108664891289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3728062693108664891289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P08AtanP0 * (q11EdgeS003G004082P08AtanDown ^ 2)) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3728062693108664891289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3728062693108664891289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P08AtanP0 * (q11EdgeS003G004082P08AtanDown ^ 2)) = q11EdgeS003G004082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P08AtanDown ^ 2) 0 q11EdgeS003G004082P08AtanP0 q11EdgeS003G004082P08AtanP1 q11EdgeS003G004082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7864d20213bc1b77 : q11EdgeS003G004082P08AtanP2 = N3.frac (13898451443748631303518651221152850188081521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P08AtanP2_exact : (q11EdgeS003G004082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G004082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G004082P08AtanP2 = N3.frac (13898451443748631303518651221152850188081521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7864d20213bc1b77
  have hBridge2 : q11EdgeS003G004082P08AtanP1 = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a2ec386839611893
  have hBridge3 : q11EdgeS003G004082P08AtanDown = N3.frac (-61057863483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61057863483 : Int) * (-61057863483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3728062693108664891289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P08AtanDown ^ 2) = (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) := pow_two q11EdgeS003G004082P08AtanDown
  have hBridge10 : (q11EdgeS003G004082P08AtanDown ^ 2) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3728062693108664891289 : Int) * (3728062693108664891289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (13898451443748631303518651221152850188081521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P08AtanP1 * (q11EdgeS003G004082P08AtanDown ^ 2)) = N3.frac (13898451443748631303518651221152850188081521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13898451443748631303518651221152850188081521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (13898451443748631303518651221152850188081521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P08AtanP1 * (q11EdgeS003G004082P08AtanDown ^ 2)) = q11EdgeS003G004082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P08AtanDown ^ 2) 1 q11EdgeS003G004082P08AtanP1 q11EdgeS003G004082P08AtanP2 q11EdgeS003G004082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_52679e526c160cb7 : q11EdgeS003G004082P08AtanP3 = N3.frac (51814298319421534147680233366498229834935233245736434682934770569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P08AtanP3_exact : (q11EdgeS003G004082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G004082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G004082P08AtanP3 = N3.frac (51814298319421534147680233366498229834935233245736434682934770569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_52679e526c160cb7
  have hBridge2 : q11EdgeS003G004082P08AtanP2 = N3.frac (13898451443748631303518651221152850188081521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7864d20213bc1b77
  have hBridge3 : q11EdgeS003G004082P08AtanDown = N3.frac (-61057863483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61057863483 : Int) * (-61057863483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3728062693108664891289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P08AtanDown ^ 2) = (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) := pow_two q11EdgeS003G004082P08AtanDown
  have hBridge10 : (q11EdgeS003G004082P08AtanDown ^ 2) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13898451443748631303518651221152850188081521 : Int) * (3728062693108664891289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (51814298319421534147680233366498229834935233245736434682934770569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P08AtanP2 * (q11EdgeS003G004082P08AtanDown ^ 2)) = N3.frac (51814298319421534147680233366498229834935233245736434682934770569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51814298319421534147680233366498229834935233245736434682934770569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (51814298319421534147680233366498229834935233245736434682934770569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P08AtanP2 * (q11EdgeS003G004082P08AtanDown ^ 2)) = q11EdgeS003G004082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P08AtanDown ^ 2) 2 q11EdgeS003G004082P08AtanP2 q11EdgeS003G004082P08AtanP3 q11EdgeS003G004082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_03961d85b42f33c8 : q11EdgeS003G004082P08AtanP4 = N3.frac (193166952534238413890887986912699120528466271774307476987284210208370838344358541673441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P08AtanP4_exact : (q11EdgeS003G004082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G004082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G004082P08AtanP4 = N3.frac (193166952534238413890887986912699120528466271774307476987284210208370838344358541673441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_03961d85b42f33c8
  have hBridge2 : q11EdgeS003G004082P08AtanP3 = N3.frac (51814298319421534147680233366498229834935233245736434682934770569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_52679e526c160cb7
  have hBridge3 : q11EdgeS003G004082P08AtanDown = N3.frac (-61057863483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61057863483 : Int) * (-61057863483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3728062693108664891289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P08AtanDown ^ 2) = (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) := pow_two q11EdgeS003G004082P08AtanDown
  have hBridge10 : (q11EdgeS003G004082P08AtanDown ^ 2) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51814298319421534147680233366498229834935233245736434682934770569 : Int) * (3728062693108664891289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (193166952534238413890887986912699120528466271774307476987284210208370838344358541673441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P08AtanP3 * (q11EdgeS003G004082P08AtanDown ^ 2)) = N3.frac (193166952534238413890887986912699120528466271774307476987284210208370838344358541673441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193166952534238413890887986912699120528466271774307476987284210208370838344358541673441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (193166952534238413890887986912699120528466271774307476987284210208370838344358541673441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P08AtanP3 * (q11EdgeS003G004082P08AtanDown ^ 2)) = q11EdgeS003G004082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P08AtanDown ^ 2) 3 q11EdgeS003G004082P08AtanP3 q11EdgeS003G004082P08AtanP4 q11EdgeS003G004082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_42def961c37517bf : q11EdgeS003G004082P08AtanP5 = N3.frac (720138509284386501891872916946966969781630056976386316519508550595880186678375807415128694713996042403555449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P08AtanP5_exact : (q11EdgeS003G004082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G004082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G004082P08AtanP5 = N3.frac (720138509284386501891872916946966969781630056976386316519508550595880186678375807415128694713996042403555449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_42def961c37517bf
  have hBridge2 : q11EdgeS003G004082P08AtanP4 = N3.frac (193166952534238413890887986912699120528466271774307476987284210208370838344358541673441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_03961d85b42f33c8
  have hBridge3 : q11EdgeS003G004082P08AtanDown = N3.frac (-61057863483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61057863483 : Int) * (-61057863483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3728062693108664891289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P08AtanDown ^ 2) = (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) := pow_two q11EdgeS003G004082P08AtanDown
  have hBridge10 : (q11EdgeS003G004082P08AtanDown ^ 2) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (193166952534238413890887986912699120528466271774307476987284210208370838344358541673441 : Int) * (3728062693108664891289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (720138509284386501891872916946966969781630056976386316519508550595880186678375807415128694713996042403555449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P08AtanP4 * (q11EdgeS003G004082P08AtanDown ^ 2)) = N3.frac (720138509284386501891872916946966969781630056976386316519508550595880186678375807415128694713996042403555449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (720138509284386501891872916946966969781630056976386316519508550595880186678375807415128694713996042403555449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (720138509284386501891872916946966969781630056976386316519508550595880186678375807415128694713996042403555449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P08AtanP4 * (q11EdgeS003G004082P08AtanDown ^ 2)) = q11EdgeS003G004082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P08AtanDown ^ 2) 4 q11EdgeS003G004082P08AtanP4 q11EdgeS003G004082P08AtanP5 q11EdgeS003G004082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a6c3660e6601ff3b : q11EdgeS003G004082P08AtanP6 = N3.frac (2684721510334009217920275717980214382898798863690724786782623329295663384951735714114768783676887510339381968868322744132668583761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G004082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P08AtanP6_exact : (q11EdgeS003G004082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G004082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G004082P08AtanP6 = N3.frac (2684721510334009217920275717980214382898798863690724786782623329295663384951735714114768783676887510339381968868322744132668583761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a6c3660e6601ff3b
  have hBridge2 : q11EdgeS003G004082P08AtanP5 = N3.frac (720138509284386501891872916946966969781630056976386316519508550595880186678375807415128694713996042403555449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_42def961c37517bf
  have hBridge3 : q11EdgeS003G004082P08AtanDown = N3.frac (-61057863483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61057863483 : Int) * (-61057863483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3728062693108664891289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P08AtanDown ^ 2) = (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanDown) := pow_two q11EdgeS003G004082P08AtanDown
  have hBridge10 : (q11EdgeS003G004082P08AtanDown ^ 2) = N3.frac (3728062693108664891289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (720138509284386501891872916946966969781630056976386316519508550595880186678375807415128694713996042403555449 : Int) * (3728062693108664891289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2684721510334009217920275717980214382898798863690724786782623329295663384951735714114768783676887510339381968868322744132668583761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P08AtanP5 * (q11EdgeS003G004082P08AtanDown ^ 2)) = N3.frac (2684721510334009217920275717980214382898798863690724786782623329295663384951735714114768783676887510339381968868322744132668583761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2684721510334009217920275717980214382898798863690724786782623329295663384951735714114768783676887510339381968868322744132668583761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2684721510334009217920275717980214382898798863690724786782623329295663384951735714114768783676887510339381968868322744132668583761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P08AtanP5 * (q11EdgeS003G004082P08AtanDown ^ 2)) = q11EdgeS003G004082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P08AtanDown ^ 2) 5 q11EdgeS003G004082P08AtanP5 q11EdgeS003G004082P08AtanP6 q11EdgeS003G004082P08AtanP5_exact hBridge19
def q11EdgeS003G004082P08AtanSeries : QI := ⟨((-953010699352453165669550086881872206636564870086567666977862869548499878299941199369411846183375189266801424510865619455016308552293790196893579601767180363563 : Rat) / (5005 * 2 ^ 520)), ((-953010699336828687954231755521225721424810258786377452970702554532524132899788725522530402480011109458365834548126266404457523014271364962577168357000899369173 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G004082P08AtanShifted : QI := ⟨((310470200211442918233804009532490423496553634235237757917430978740290404881078513613738324521695537506490446179395127210024904175990314913517518326225210446120503125764427461 : Rat) / (477313995361328125 * 2 ^ 520)), ((310470200212932984547516763176441857330175519992645193054187288124940920339583358609247003657615999957405687512808244914246644286057376044879690147314465092104383456002486587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G004082P08AtanPositive : QI := ⟨((2263015686282677785449479751030824637884205903777568868933344081505349874569827936125042546086815927985558404264730987798001046320579523444798506739198306479393940958680403653 : Rat) / (477313995361328125 * 2 ^ 520)), ((2263015686284167851771384164671036166747535796751287370948522537610223159664014717769211800048239088510069029004189680655492880357675803653861244744793639321493775929210876219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G004082P08AtanValue : QI := ⟨((759373576919 : Rat) / 549755813888), ((94921697115 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_ab361f9465a61bef : q11EdgeS003G004082P08AtanSeries.lo = N3.frac (-953010699352453165669550086881872206636564870086567666977862869548499878299941199369411846183375189266801424510865619455016308552293790196893579601767180363563) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_496d1056d86e0fc6 : q11EdgeS003G004082P08AtanSeries.hi = N3.frac (-953010699336828687954231755521225721424810258786377452970702554532524132899788725522530402480011109458365834548126266404457523014271364962577168357000899369173) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P08AtanSeries_exact : atser q11EdgeS003G004082P08AtanRatio = q11EdgeS003G004082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G004082P08AtanRatio q11EdgeS003G004082P08AtanDown q11EdgeS003G004082P08AtanUp q11EdgeS003G004082P08AtanH0 q11EdgeS003G004082P08AtanP6 q11EdgeS003G004082P08AtanSeries
    q11EdgeS003G004082P08AtanDown_exact q11EdgeS003G004082P08AtanUp_exact q11EdgeS003G004082P08AtanH0_exact q11EdgeS003G004082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P08AtanDown = N3.frac (-61057863483) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G004082P08AtanUp = N3.frac (-30528931741) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G004082P08AtanH0 = N3.frac (993146159411223916620618052755418701806567732413454813079606793788767378321174165524601593320850915503842186241367678908277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1c75a616baa34e9
  have hBridge7 : q11EdgeS003G004082P08AtanP6 = N3.frac (2684721510334009217920275717980214382898798863690724786782623329295663384951735714114768783676887510339381968868322744132668583761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a6c3660e6601ff3b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-61057863483 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61057863482 rfl
  have hBridge11 : q11EdgeS003G004082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-61057863483 : Int) * (993146159411223916620618052755418701806567732413454813079606793788767378321174165524601593320850915503842186241367678908277 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-60639382619996265558966271768225647083410498078493598089403914426473890924378065926867569162948799816229164369501688625990155544748791 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanH0) = N3.frac (-60639382619996265558966271768225647083410498078493598089403914426473890924378065926867569162948799816229164369501688625990155544748791) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G004082P08AtanDown) = N3.frac (61057863483) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-61057863483) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (61057863483 : Int) * (2684721510334009217920275717980214382898798863690724786782623329295663384951735714114768783676887510339381968868322744132668583761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (163923359467847508559839791966155738286107950823903799564697698036745569502304755776315068587853356388649735253753806114436417627762088699563 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G004082P08AtanDown) * q11EdgeS003G004082P08AtanP6) = N3.frac (163923359467847508559839791966155738286107950823903799564697698036745569502304755776315068587853356388649735253753806114436417627762088699563) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (163923359467847508559839791966155738286107950823903799564697698036745569502304755776315068587853356388649735253753806114436417627762088699563 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (163923359467847508559839791966155738286107950823903799564697698036745569502304755776315068587853356388649735253753806114436417627762088699563 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G004082P08AtanDown) * q11EdgeS003G004082P08AtanP6) / (13 : Rat)) = N3.frac (163923359467847508559839791966155738286107950823903799564697698036745569502304755776315068587853356388649735253753806114436417627762088699563) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-60639382619996265558966271768225647083410498078493598089403914426473890924378065926867569162948799816229164369501688625990155544748791 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (163923359467847508559839791966155738286107950823903799564697698036745569502304755776315068587853356388649735253753806114436417627762088699563 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-953010699352453165669550086881872206636564870086567666977862869548499878299941199369411846183375189266801424510865619455016308552293790196893579601767180363563 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanH0) - (((-q11EdgeS003G004082P08AtanDown) * q11EdgeS003G004082P08AtanP6) / (13 : Rat))) = N3.frac (-953010699352453165669550086881872206636564870086567666977862869548499878299941199369411846183375189266801424510865619455016308552293790196893579601767180363563) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-60639382619996265558966271768225647083410498078493598089403914426473890924378065926867569162948799816229164369501688625990155544748791 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (163923359467847508559839791966155738286107950823903799564697698036745569502304755776315068587853356388649735253753806114436417627762088699563 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-953010699352453039448563296639290615559925056146649186674740735142574213482713711075323329408713241504198611863781200194720163161863082080852006224958881700053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanH0) + (((-q11EdgeS003G004082P08AtanDown) * q11EdgeS003G004082P08AtanP6) / (13 : Rat))) = N3.frac (-953010699352453039448563296639290615559925056146649186674740735142574213482713711075323329408713241504198611863781200194720163161863082080852006224958881700053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-30528931741 : Int) * 1099511627776 - (-61057863483 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G004082P08AtanUp - q11EdgeS003G004082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-953010699352453039448563296639290615559925056146649186674740735142574213482713711075323329408713241504198611863781200194720163161863082080852006224958881700053 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-953010699336828687954231755521225721424810258786377452970702554532524132899788725522530402480011109458365834548126266404457523014271364962577168357000899369173 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanH0) + (((-q11EdgeS003G004082P08AtanDown) * q11EdgeS003G004082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G004082P08AtanUp - q11EdgeS003G004082P08AtanDown)) = N3.frac (-953010699336828687954231755521225721424810258786377452970702554532524132899788725522530402480011109458365834548126266404457523014271364962577168357000899369173) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G004082P08AtanSeries.lo = N3.frac (-953010699352453165669550086881872206636564870086567666977862869548499878299941199369411846183375189266801424510865619455016308552293790196893579601767180363563) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab361f9465a61bef
  have hBridge53 : q11EdgeS003G004082P08AtanSeries.hi = N3.frac (-953010699336828687954231755521225721424810258786377452970702554532524132899788725522530402480011109458365834548126266404457523014271364962577168357000899369173) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_496d1056d86e0fc6
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-953010699352453165669550086881872206636564870086567666977862869548499878299941199369411846183375189266801424510865619455016308552293790196893579601767180363563 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-953010699352453165669550086881872206636564870086567666977862869548499878299941199369411846183375189266801424510865619455016308552293790196893579601767180363563 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanH0) - (((-q11EdgeS003G004082P08AtanDown) * q11EdgeS003G004082P08AtanP6) / (13 : Rat))) = q11EdgeS003G004082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-953010699336828687954231755521225721424810258786377452970702554532524132899788725522530402480011109458365834548126266404457523014271364962577168357000899369173 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-953010699336828687954231755521225721424810258786377452970702554532524132899788725522530402480011109458365834548126266404457523014271364962577168357000899369173 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G004082P08AtanDown * q11EdgeS003G004082P08AtanH0) + (((-q11EdgeS003G004082P08AtanDown) * q11EdgeS003G004082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G004082P08AtanUp - q11EdgeS003G004082P08AtanDown)) = q11EdgeS003G004082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ddb21b28b808dc71 : q11EdgeS003G004082P08AtanShifted.lo = N3.frac (310470200211442918233804009532490423496553634235237757917430978740290404881078513613738324521695537506490446179395127210024904175990314913517518326225210446120503125764427461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6fb33e87be330adb : q11EdgeS003G004082P08AtanShifted.hi = N3.frac (310470200212932984547516763176441857330175519992645193054187288124940920339583358609247003657615999957405687512808244914246644286057376044879690147314465092104383456002486587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P08AtanShifted_exact : atanS q11EdgeS003G004082P08AtanReduced = q11EdgeS003G004082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G004082P08AtanReduced q11EdgeS003G004082P08AtanRatio q11EdgeS003G004082P08AtanIndex q11EdgeS003G004082P08AtanSeries q11EdgeS003G004082P08AtanShifted
    q11EdgeS003G004082P08AtanIndex_exact q11EdgeS003G004082P08AtanRatio_exact q11EdgeS003G004082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G004082P08AtanSeries.lo = N3.frac (-953010699352453165669550086881872206636564870086567666977862869548499878299941199369411846183375189266801424510865619455016308552293790196893579601767180363563) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab361f9465a61bef
  have hBridge9 : q11EdgeS003G004082P08AtanSeries.hi = N3.frac (-953010699336828687954231755521225721424810258786377452970702554532524132899788725522530402480011109458365834548126266404457523014271364962577168357000899369173) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_496d1056d86e0fc6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-953010699352453165669550086881872206636564870086567666977862869548499878299941199369411846183375189266801424510865619455016308552293790196893579601767180363563 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (310470200211442918233804009532490423496553634235237757917430978740290404881078513613738324521695537506490446179395127210024904175990314913517518326225210446120503125764427461 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G004082P08AtanSeries.lo) = N3.frac (310470200211442918233804009532490423496553634235237757917430978740290404881078513613738324521695537506490446179395127210024904175990314913517518326225210446120503125764427461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-953010699336828687954231755521225721424810258786377452970702554532524132899788725522530402480011109458365834548126266404457523014271364962577168357000899369173 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (310470200212932984547516763176441857330175519992645193054187288124940920339583358609247003657615999957405687512808244914246644286057376044879690147314465092104383456002486587 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G004082P08AtanSeries.hi) = N3.frac (310470200212932984547516763176441857330175519992645193054187288124940920339583358609247003657615999957405687512808244914246644286057376044879690147314465092104383456002486587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G004082P08AtanShifted.lo = N3.frac (310470200211442918233804009532490423496553634235237757917430978740290404881078513613738324521695537506490446179395127210024904175990314913517518326225210446120503125764427461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddb21b28b808dc71
  have hBridge21 : q11EdgeS003G004082P08AtanShifted.hi = N3.frac (310470200212932984547516763176441857330175519992645193054187288124940920339583358609247003657615999957405687512808244914246644286057376044879690147314465092104383456002486587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fb33e87be330adb
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (310470200211442918233804009532490423496553634235237757917430978740290404881078513613738324521695537506490446179395127210024904175990314913517518326225210446120503125764427461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (310470200211442918233804009532490423496553634235237757917430978740290404881078513613738324521695537506490446179395127210024904175990314913517518326225210446120503125764427461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G004082P08AtanSeries.lo) = q11EdgeS003G004082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (310470200212932984547516763176441857330175519992645193054187288124940920339583358609247003657615999957405687512808244914246644286057376044879690147314465092104383456002486587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (310470200212932984547516763176441857330175519992645193054187288124940920339583358609247003657615999957405687512808244914246644286057376044879690147314465092104383456002486587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G004082P08AtanSeries.hi) = q11EdgeS003G004082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G004082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9076b27d1fb4db92 : q11EdgeS003G004082P08AtanPositive.lo = N3.frac (2263015686282677785449479751030824637884205903777568868933344081505349874569827936125042546086815927985558404264730987798001046320579523444798506739198306479393940958680403653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40e40afbb7dd59e5 : q11EdgeS003G004082P08AtanPositive.hi = N3.frac (2263015686284167851771384164671036166747535796751287370948522537610223159664014717769211800048239088510069029004189680655492880357675803653861244744793639321493775929210876219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P08AtanPositive_exact : atanP q11EdgeS003G004082P08AtanMagnitude = q11EdgeS003G004082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G004082P08AtanMagnitude q11EdgeS003G004082P08AtanReduced q11EdgeS003G004082P08AtanShifted q11EdgeS003G004082P08AtanPositive
    q11EdgeS003G004082P08AtanReduced_exact q11EdgeS003G004082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P08AtanMagnitude = N3.frac (1429443003387094352191) (274174847175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt7 : (1 : Int) * 274174847175000000000 < (1429443003387094352191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1155268156212094352190 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G004082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G004082P08AtanShifted.lo = N3.frac (310470200211442918233804009532490423496553634235237757917430978740290404881078513613738324521695537506490446179395127210024904175990314913517518326225210446120503125764427461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddb21b28b808dc71
  have hBridge24 : q11EdgeS003G004082P08AtanShifted.hi = N3.frac (310470200212932984547516763176441857330175519992645193054187288124940920339583358609247003657615999957405687512808244914246644286057376044879690147314465092104383456002486587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fb33e87be330adb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (310470200212932984547516763176441857330175519992645193054187288124940920339583358609247003657615999957405687512808244914246644286057376044879690147314465092104383456002486587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2263015686282677785449479751030824637884205903777568868933344081505349874569827936125042546086815927985558404264730987798001046320579523444798506739198306479393940958680403653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082P08AtanShifted.hi) = N3.frac (2263015686282677785449479751030824637884205903777568868933344081505349874569827936125042546086815927985558404264730987798001046320579523444798506739198306479393940958680403653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (310470200211442918233804009532490423496553634235237757917430978740290404881078513613738324521695537506490446179395127210024904175990314913517518326225210446120503125764427461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2263015686284167851771384164671036166747535796751287370948522537610223159664014717769211800048239088510069029004189680655492880357675803653861244744793639321493775929210876219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082P08AtanShifted.lo) = N3.frac (2263015686284167851771384164671036166747535796751287370948522537610223159664014717769211800048239088510069029004189680655492880357675803653861244744793639321493775929210876219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G004082P08AtanPositive.lo = N3.frac (2263015686282677785449479751030824637884205903777568868933344081505349874569827936125042546086815927985558404264730987798001046320579523444798506739198306479393940958680403653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9076b27d1fb4db92
  have hBridge46 : q11EdgeS003G004082P08AtanPositive.hi = N3.frac (2263015686284167851771384164671036166747535796751287370948522537610223159664014717769211800048239088510069029004189680655492880357675803653861244744793639321493775929210876219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40e40afbb7dd59e5
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2263015686282677785449479751030824637884205903777568868933344081505349874569827936125042546086815927985558404264730987798001046320579523444798506739198306479393940958680403653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2263015686282677785449479751030824637884205903777568868933344081505349874569827936125042546086815927985558404264730987798001046320579523444798506739198306479393940958680403653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082P08AtanShifted.hi) = q11EdgeS003G004082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2263015686284167851771384164671036166747535796751287370948522537610223159664014717769211800048239088510069029004189680655492880357675803653861244744793639321493775929210876219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2263015686284167851771384164671036166747535796751287370948522537610223159664014717769211800048239088510069029004189680655492880357675803653861244744793639321493775929210876219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082P08AtanShifted.lo) = q11EdgeS003G004082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G004082P08AtanValue_exact : atanI q11EdgeS003G004082P08AtanArgument = q11EdgeS003G004082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G004082P08AtanArgument q11EdgeS003G004082P08AtanMagnitude q11EdgeS003G004082P08AtanPositive q11EdgeS003G004082P08AtanValue
    q11EdgeS003G004082P08AtanMagnitude_exact q11EdgeS003G004082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P08AtanArgument = N3.frac (1429443003387094352191) (274174847175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt7 : (0 : Int) * 274174847175000000000 ≤ (1429443003387094352191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1429443003387094352191 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G004082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082P08AtanPositive.lo = N3.frac (2263015686282677785449479751030824637884205903777568868933344081505349874569827936125042546086815927985558404264730987798001046320579523444798506739198306479393940958680403653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9076b27d1fb4db92
  have hBridge10 : q11EdgeS003G004082P08AtanPositive.hi = N3.frac (2263015686284167851771384164671036166747535796751287370948522537610223159664014717769211800048239088510069029004189680655492880357675803653861244744793639321493775929210876219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40e40afbb7dd59e5
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1518747153838 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2263015686282677785449479751030824637884205903777568868933344081505349874569827936125042546086815927985558404264730987798001046320579523444798506739198306479393940958680403653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1564596202783165674013605298687688342748402214150457222828418810017702452517282215552170683748159661720442236227271054940880517929701791867638249625203281430328577462766665728 rfl
  have hInt13 : (2263015686282677785449479751030824637884205903777568868933344081505349874569827936125042546086815927985558404264730987798001046320579523444798506739198306479393940958680403653 : Int) * 1099511627776 < ((1518747153838 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 73735796468853331927996144574525032936027129894096704307968519714412512583257399166905997460955368933576549178572760599232718971513847355552678433279406569671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G004082P08AtanPositive.lo) = N3.frac (1518747153838) 1099511627776 := root129_rdn_cert (1518747153838 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1518747153840 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2263015686284167851771384164671036166747535796751287370948522537610223159664014717769211800048239088510069029004189680655492880357675803653861244744793639321493775929210876219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1564609450622465713899799564906932626277068208423103826687821740411413247979956643209009540390267584155346731675498478156139902129670804483991530732422523779257458715938258943 rfl
  have hInt17 : (2263015686284167851771384164671036166747535796751287370948522537610223159664014717769211800048239088510069029004189680655492880357675803653861244744793639321493775929210876219 : Int) * 1099511627776 ≤ (1518747153840 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 73722548629553292041801878355280749407361135621450100448565589320701717120582971510067140818847446498672053730345337383973334771544834739199397326060164220742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G004082P08AtanPositive.hi) = N3.frac (1518747153840) 1099511627776 := root129_rup_cert (1518747153840 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G004082P08AtanValue.lo = N3.frac (759373576919) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G004082P08AtanValue.hi = N3.frac (94921697115) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1518747153838 : Int) * 549755813888 = (759373576919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G004082P08AtanPositive.lo) = q11EdgeS003G004082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1518747153840 : Int) * 68719476736 = (94921697115 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G004082P08AtanPositive.hi) = q11EdgeS003G004082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G004082P08 : EV := ⟨⟨((-737569486545 : Rat) / 1099511627776), ((-368784743259 : Rat) / 549755813888)⟩, ⟨((314621696527 : Rat) / 2199023255552), ((78655424143 : Rat) / 549755813888)⟩, ⟨((759373576919 : Rat) / 549755813888), ((94921697115 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G004082P08AtU_exact : edge q11EdgeS003G004082P08U q11EdgeS003G004082Y = q11EdgeS003G004082P08 := by
  refine q11Edge082_exact q11EdgeS003G004082P08U q11EdgeS003G004082Y q11EdgeS003G004082P08LogArgument q11EdgeS003G004082P08AtanArgument q11EdgeS003G004082P08LogValue q11EdgeS003G004082P08AtanValue q11EdgeS003G004082P08
    q11EdgeS003G004082P08LogArgument_exact q11EdgeS003G004082P08AtanArgument_exact q11EdgeS003G004082P08LogValue_exact q11EdgeS003G004082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P08U = N3.frac (1429443003387094352191) (1261467645059924045000) := rfl
  have hBridge5 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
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
  have hInt17 : 0 < (1261467645059924045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261467645059924044999 rfl
  have hInt18 : (0 : Int) * 1261467645059924045000 ≤ (1429443003387094352191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1429443003387094352191 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G004082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252293529011984809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252293529011984808 rfl
  have hInt22 : (0 : Int) * 252293529011984809 ≤ (54834969435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54834969435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G004082P08LogValue.lo = N3.frac (314621696527) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G004082P08LogValue.hi = N3.frac (78655424143) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (314621696527 : Int) * (2199023255552 : Int) = (314621696527 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P08LogValue.lo) = N3.frac (314621696527) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (78655424143 : Int) * (549755813888 : Int) = (78655424143 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P08LogValue.hi) = N3.frac (78655424143) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G004082P08AtanValue.lo = N3.frac (759373576919) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G004082P08AtanValue.hi = N3.frac (94921697115) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((314621696527 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1884401559025 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1884401559025) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110959867504527559342469781913600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1429443003387094352191 : Int) * (-1884401559025 : Int) * (110959867504527559342469781913600 : Int) = (-107745784964800758113339712982951 : Int) * 1261467645059924045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P08LogValue.lo) - (1 : Rat))) = N3.frac (-107745784964800758113339712982951) (110959867504527559342469781913600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2167184912197803893407612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (54834969435000000 : Int) * (759373576919 : Int) * (2167184912197803893407612928 : Int) = (650628545001562288605703125 : Int) * 252293529011984809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G004082Y * q11EdgeS003G004082P08AtanValue.lo) = N3.frac (650628545001562288605703125) (2167184912197803893407612928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110959867504527559342469781913600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2167184912197803893407612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110959867504527559342469781913600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-107745784964800758113339712982951 : Int) * 2167184912197803893407612928 + (650628545001562288605703125 : Int) * 110959867504527559342469781913600) * (110959867504527559342469781913600 : Int) = (-74433603460720768936727712982951 : Int) * 110959867504527559342469781913600 * 2167184912197803893407612928 := rfl
  have hBridge57 : ((q11EdgeS003G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P08AtanValue.lo)) = N3.frac (-74433603460720768936727712982951) (110959867504527559342469781913600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((78655424143 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-471100389745 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P08LogValue.hi) - (1 : Rat)) = N3.frac (-471100389745) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (138699834380659449178087227392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1429443003387094352191 : Int) * (-471100389745 : Int) * (138699834380659449178087227392000 : Int) = (-134682231202784700884053678936259 : Int) * 1261467645059924045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P08LogValue.hi) - (1 : Rat))) = N3.frac (-134682231202784700884053678936259) (138699834380659449178087227392000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (270898114024725486675951616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (54834969435000000 : Int) * (94921697115 : Int) * (270898114024725486675951616 : Int) = (81328568125302385625390625 : Int) * 252293529011984809 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G004082Y * q11EdgeS003G004082P08AtanValue.hi) = N3.frac (81328568125302385625390625) (270898114024725486675951616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (138699834380659449178087227392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (270898114024725486675951616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (138699834380659449178087227392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-134682231202784700884053678936259 : Int) * 270898114024725486675951616 + (81328568125302385625390625 : Int) * 138699834380659449178087227392000) * (138699834380659449178087227392000 : Int) = (-93042004322629879443853678936259 : Int) * 138699834380659449178087227392000 * 270898114024725486675951616 := rfl
  have hBridge77 : ((q11EdgeS003G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P08AtanValue.hi)) = N3.frac (-93042004322629879443853678936259) (138699834380659449178087227392000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110959867504527559342469781913600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-737569486545 : Int) * 110959867504527559342469781913600 ≤ (-74433603460720768936727712982951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85222875195590405417897006465024 rfl
  have hInt80 : (-74433603460720768936727712982951 : Int) * 1099511627776 < ((-737569486545 : Int)+1) * 110959867504527559342469781913600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25736992308937153924572775448575 rfl
  have hBridge81 : (rdn ((q11EdgeS003G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P08AtanValue.lo))) = N3.frac (-737569486545) 1099511627776 := root129_rdn_cert (-737569486545 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (138699834380659449178087227392000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-737569486518 : Int)-1) * 138699834380659449178087227392000 < (-93042004322629879443853678936259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96925294400972768537614290518015 rfl
  have hInt84 : (-93042004322629879443853678936259 : Int) * 1099511627776 ≤ (-737569486518 : Int) * 138699834380659449178087227392000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41774539979686680640472936873984 rfl
  have hBridge85 : (rup ((q11EdgeS003G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P08AtanValue.hi))) = N3.frac (-737569486518) 1099511627776 := root129_rup_cert (-737569486518 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G004082P08.g.lo = N3.frac (-737569486545) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-737569486545 : Int) * 1099511627776 = (-737569486545 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P08AtanValue.lo))) = q11EdgeS003G004082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G004082P08.g.hi = N3.frac (-368784743259) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-737569486518 : Int) * 549755813888 = (-368784743259 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P08AtanValue.hi))) = q11EdgeS003G004082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G004082P08.l.lo = N3.frac (314621696527) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (314621696527 : Int) * 2199023255552 = (314621696527 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P08LogValue.lo) = q11EdgeS003G004082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G004082P08.l.hi = N3.frac (78655424143) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (78655424143 : Int) * 549755813888 = (78655424143 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P08LogValue.hi) = q11EdgeS003G004082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G004082P08.a.lo = N3.frac (759373576919) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (759373576919 : Int) * 549755813888 = (759373576919 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G004082P08AtanValue.lo = q11EdgeS003G004082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G004082P08.a.hi = N3.frac (94921697115) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (94921697115 : Int) * 68719476736 = (94921697115 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G004082P08AtanValue.hi = q11EdgeS003G004082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G004082P08_exact : edge (q11EdgeS003G004082X - pinnedEdge 8) q11EdgeS003G004082Y = q11EdgeS003G004082P08 := by
  rw [q11EdgeS003G004082P08U_exact]
  exact q11EdgeS003G004082P08AtU_exact

end Li2Lean.P0.Q11Data
end
