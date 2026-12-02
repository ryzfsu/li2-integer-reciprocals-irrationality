/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G001.Coordinates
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
def q11EdgeS004G001082F01U : Rat := ((19989254971521440170229 : Rat) / 5338757572619232605000)
def q11EdgeS004G001082F01LogArgument : Rat := ((408452707249357200390332648767846448497912441 : Rat) / 28502332419199200701929519139095086025000000)
def q11EdgeS004G001082F01AtanArgument : Rat := ((19989254971521440170229 : Rat) / 2980334365950000000000)
theorem q11EdgeS004G001082F01U_exact : q11EdgeS004G001082X + frequencyEdge 1 = q11EdgeS004G001082F01U := by
  have hBridge1 : q11EdgeS004G001082X = N3.frac (11981118612592591262729) (5338757572619232605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11981118612592591262729 : Int) * 2 + (3 : Int) * 5338757572619232605000) * (5338757572619232605000 : Int) = (19989254971521440170229 : Int) * 5338757572619232605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G001082X + frequencyEdge 1) = N3.frac (19989254971521440170229) (5338757572619232605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G001082F01U = N3.frac (19989254971521440170229) (5338757572619232605000) := rfl
  have hInt9 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19989254971521440170229 : Int) * 5338757572619232605000 = (19989254971521440170229 : Int) * 5338757572619232605000 := rfl
  have hBridge12 : (q11EdgeS004G001082X + frequencyEdge 1) = q11EdgeS004G001082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G001082F01LogArgument_exact : q11EdgeS004G001082F01U ^ 2 + q11EdgeS004G001082Y ^ 2 = q11EdgeS004G001082F01LogArgument := by
  have hBridge1 : q11EdgeS004G001082F01U = N3.frac (19989254971521440170229) (5338757572619232605000) := rfl
  have hInt2 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19989254971521440170229 : Int) * (19989254971521440170229 : Int) * (28502332419199200701929519139095086025000000 : Int) = (399570314316494611870930148767846448497912441 : Int) * 5338757572619232605000 * 5338757572619232605000 := rfl
  have hBridge6 : (q11EdgeS004G001082F01U * q11EdgeS004G001082F01U) = N3.frac (399570314316494611870930148767846448497912441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F01U ^ 2) = (q11EdgeS004G001082F01U * q11EdgeS004G001082F01U) := pow_two q11EdgeS004G001082F01U
  have hBridge8 : (q11EdgeS004G001082F01U ^ 2) = N3.frac (399570314316494611870930148767846448497912441) (28502332419199200701929519139095086025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt10 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (596066873190000000 : Int) * (596066873190000000 : Int) * (1140093296767968028077180765563803441 : Int) = (355295717314503540776100000000000000 : Int) * 1067751514523846521 * 1067751514523846521 := rfl
  have hBridge14 : (q11EdgeS004G001082Y * q11EdgeS004G001082Y) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G001082Y ^ 2) = (q11EdgeS004G001082Y * q11EdgeS004G001082Y) := pow_two q11EdgeS004G001082Y
  have hBridge16 : (q11EdgeS004G001082Y ^ 2) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := hBridge15.trans hBridge14
  have hInt17 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((399570314316494611870930148767846448497912441 : Int) * 1140093296767968028077180765563803441 + (355295717314503540776100000000000000 : Int) * 28502332419199200701929519139095086025000000) * (28502332419199200701929519139095086025000000 : Int) = (408452707249357200390332648767846448497912441 : Int) * 28502332419199200701929519139095086025000000 * 1140093296767968028077180765563803441 := rfl
  have hBridge21 : ((q11EdgeS004G001082F01U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = N3.frac (408452707249357200390332648767846448497912441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G001082F01LogArgument = N3.frac (408452707249357200390332648767846448497912441) (28502332419199200701929519139095086025000000) := rfl
  have hInt23 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (408452707249357200390332648767846448497912441 : Int) * 28502332419199200701929519139095086025000000 = (408452707249357200390332648767846448497912441 : Int) * 28502332419199200701929519139095086025000000 := rfl
  have hBridge26 : ((q11EdgeS004G001082F01U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = q11EdgeS004G001082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G001082F01AtanArgument_exact : q11EdgeS004G001082F01U / q11EdgeS004G001082Y = q11EdgeS004G001082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G001082F01U = N3.frac (19989254971521440170229) (5338757572619232605000) := rfl
  have hBridge2 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (596066873190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19989254971521440170229 : Int) * 1067751514523846521 * (2980334365950000000000 : Int) = (19989254971521440170229 : Int) * 5338757572619232605000 * (596066873190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G001082F01U / q11EdgeS004G001082Y) = N3.frac (19989254971521440170229) (2980334365950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G001082F01AtanArgument = N3.frac (19989254971521440170229) (2980334365950000000000) := rfl
  have hInt10 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19989254971521440170229 : Int) * 2980334365950000000000 = (19989254971521440170229 : Int) * 2980334365950000000000 := rfl
  have hBridge13 : (q11EdgeS004G001082F01U / q11EdgeS004G001082Y) = q11EdgeS004G001082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G001082F01LogK : Int := 4
def q11EdgeS004G001082F01LogDown : Rat := ((984784539761 : Rat) / 1099511627776)
def q11EdgeS004G001082F01LogUp : Rat := ((492392269881 : Rat) / 549755813888)
def q11EdgeS004G001082F01LogY : Rat := ((-114727088015 : Rat) / 2084296167537)
theorem q11EdgeS004G001082F01LogK_exact : logRed q11EdgeS004G001082F01LogArgument = q11EdgeS004G001082F01LogK := by
  have hBridge1 : q11EdgeS004G001082F01LogArgument = N3.frac (408452707249357200390332648767846448497912441) (28502332419199200701929519139095086025000000) := rfl
  have hInt2 : (28502332419199200701929519139095086025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4170906182010034391430848640419381360617161 : Int) * 408452707249357200390332648767846448497912441 + (-59771175799546844686085012052287735460620156 : Int) * 28502332419199200701929519139095086025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G001082F01LogArgument.num = (408452707249357200390332648767846448497912441 : Int) ∧ q11EdgeS004G001082F01LogArgument.den = (28502332419199200701929519139095086025000000 : Nat) := N3.canonical hInt2 (4170906182010034391430848640419381360617161) (-59771175799546844686085012052287735460620156) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 408452707249357200390332648767846448497912441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (408452707249357200390332648767846448497912441 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 408452707249357200390332648767846448497912441 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 28502332419199200701929519139095086025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28502332419199200701929519139095086025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28502332419199200701929519139095086025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (456037318707187211230872306225521376400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (408452707249357200390332648767846448497912441 : Int) * 1 * (456037318707187211230872306225521376400000000 : Int) = (408452707249357200390332648767846448497912441 : Int) * 28502332419199200701929519139095086025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G001082F01LogArgument / pow2z (4 : Int)) = N3.frac (408452707249357200390332648767846448497912441) (456037318707187211230872306225521376400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (456037318707187211230872306225521376400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456037318707187211230872306225521376399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (408452707249357200390332648767846448497912441 : Int) * 3 ≤ (4 : Int) * 456037318707187211230872306225521376400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 598791153080677243752491278598546160106262677 rfl
  have hBridge42 : (q11EdgeS004G001082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (456037318707187211230872306225521376400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456037318707187211230872306225521376399999999 rfl
  have hInt45 : (2 : Int) * 456037318707187211230872306225521376400000000 ≤ (408452707249357200390332648767846448497912441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313283484333697178709253333852496592693737323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G001082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G001082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G001082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 408452707249357200390332648767846448497912441 : Int) - (Nat.log2 28502332419199200701929519139095086025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G001082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G001082F01LogDown_exact : rdn (q11EdgeS004G001082F01LogArgument / pow2z q11EdgeS004G001082F01LogK) = q11EdgeS004G001082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G001082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G001082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F01LogArgument = N3.frac (408452707249357200390332648767846448497912441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (456037318707187211230872306225521376400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (408452707249357200390332648767846448497912441 : Int) * 1 * (456037318707187211230872306225521376400000000 : Int) = (408452707249357200390332648767846448497912441 : Int) * 28502332419199200701929519139095086025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F01LogArgument / pow2z q11EdgeS004G001082F01LogK) = N3.frac (408452707249357200390332648767846448497912441) (456037318707187211230872306225521376400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (456037318707187211230872306225521376400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (984784539761 : Int) * 456037318707187211230872306225521376400000000 ≤ (408452707249357200390332648767846448497912441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 356897595981198819991805587619011101431561216 rfl
  have hInt18 : (408452707249357200390332648767846448497912441 : Int) * 1099511627776 < ((984784539761 : Int)+1) * 456037318707187211230872306225521376400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99139722725988391239066718606510274968438783 rfl
  have hBridge19 : (rdn (q11EdgeS004G001082F01LogArgument / pow2z q11EdgeS004G001082F01LogK)) = N3.frac (984784539761) 1099511627776 := root129_rdn_cert (984784539761 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082F01LogDown = N3.frac (984784539761) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (984784539761 : Int) * 1099511627776 = (984784539761 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G001082F01LogArgument / pow2z q11EdgeS004G001082F01LogK)) = q11EdgeS004G001082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082F01LogUp_exact : rup (q11EdgeS004G001082F01LogArgument / pow2z q11EdgeS004G001082F01LogK) = q11EdgeS004G001082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G001082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G001082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F01LogArgument = N3.frac (408452707249357200390332648767846448497912441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (456037318707187211230872306225521376400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (408452707249357200390332648767846448497912441 : Int) * 1 * (456037318707187211230872306225521376400000000 : Int) = (408452707249357200390332648767846448497912441 : Int) * 28502332419199200701929519139095086025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F01LogArgument / pow2z q11EdgeS004G001082F01LogK) = N3.frac (408452707249357200390332648767846448497912441) (456037318707187211230872306225521376400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (456037318707187211230872306225521376400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((984784539762 : Int)-1) * 456037318707187211230872306225521376400000000 < (408452707249357200390332648767846448497912441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356897595981198819991805587619011101431561215 rfl
  have hInt18 : (408452707249357200390332648767846448497912441 : Int) * 1099511627776 ≤ (984784539762 : Int) * 456037318707187211230872306225521376400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99139722725988391239066718606510274968438784 rfl
  have hBridge19 : (rup (q11EdgeS004G001082F01LogArgument / pow2z q11EdgeS004G001082F01LogK)) = N3.frac (984784539762) 1099511627776 := root129_rup_cert (984784539762 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082F01LogUp = N3.frac (492392269881) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (984784539762 : Int) * 549755813888 = (492392269881 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G001082F01LogArgument / pow2z q11EdgeS004G001082F01LogK)) = q11EdgeS004G001082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082F01LogY_exact : logCoordinate q11EdgeS004G001082F01LogDown = q11EdgeS004G001082F01LogY := by
  have hBridge1 : q11EdgeS004G001082F01LogDown = N3.frac (984784539761) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((984784539761 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-114727088015 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G001082F01LogDown - (1 : Rat)) = N3.frac (-114727088015) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((984784539761 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2084296167537 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G001082F01LogDown + (1 : Rat)) = N3.frac (2084296167537) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-114727088015 : Int) * 1099511627776 * (2084296167537 : Int) = (-114727088015 : Int) * 1099511627776 * (2084296167537 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G001082F01LogDown - (1 : Rat)) / (q11EdgeS004G001082F01LogDown + (1 : Rat))) = N3.frac (-114727088015) (2084296167537) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G001082F01LogDown = ((q11EdgeS004G001082F01LogDown - (1 : Rat)) / (q11EdgeS004G001082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G001082F01LogDown = N3.frac (-114727088015) (2084296167537) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G001082F01LogY = N3.frac (-114727088015) (2084296167537) := rfl
  have hInt23 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-114727088015 : Int) * 2084296167537 = (-114727088015 : Int) * 2084296167537 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G001082F01LogDown = q11EdgeS004G001082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G001082F01LogH0 : Rat := ((13252008324230611688614503883798924416853505652251461388461130248162703181679555210660187855166867167233119008786841368736572 : Rat) / 13238613875991572848242587494335174501151093286873472832649923113427086458573636130307171775311135438327977597867804053166597)
def q11EdgeS004G001082F01LogH1 : Rat := ((1017636995913558632094520014770210648304028902730338494987684246565729761562006016913573347503717911 : Rat) / 3047359248489441266524531151227332047435974493319067030772251895319897576310702079208133813518210213)
def q11EdgeS004G001082F01LogH2 : Rat := ((702984693471181794636611232168180193927720595276103756305685172309207373152 : Rat) / 3507315220589353632552941843493157787634518475635416800866577884447670071385)
def q11EdgeS004G001082F01LogH3 : Rat := ((23121320850292837004399144016874016747395445646719 : Rat) / 161467802822071750475460540794385553493211436008933)
def q11EdgeS004G001082F01LogH4 : Rat := ((591427856748435798874964 : Rat) / 5309688406011520633234451)
def q11EdgeS004G001082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082F01LogP1 : Rat := ((13162304724401556640225 : Rat) / 4344290514009425972646369)
def q11EdgeS004G001082F01LogP2 : Rat := ((173246265658003537901335419581108790088050625 : Rat) / 18872860070112282523105777495447662096609128884161)
def q11EdgeS004G001082F01LogP3 : Rat := ((2280320140955267123696615938621774027561653840016624890894711390625 : Rat) / 81989186974816058942796043094645246983664068261607145994283638857218261409)
def q11EdgeS004G001082F01LogP4 : Rat := ((30014268564443536029353255799944082910750406935240386305000989872771834312740412562890625 : Rat) / 356184847226038589593776368325272576973035979738592250350003468284143872555796346920431224956673921)
def q11EdgeS004G001082F01LogP5 : Rat := ((395056948925232281553969341705050231810708292265146670680366102504428173357337933656878632514147240889150390625 : Rat) / 1547370453037976047197185551285929487147530384180016305114926078192776339313801625620318778932470375908464914036496577642849)
def q11EdgeS004G001082F01LogP6 : Rat := ((5199859945246249323403064426984076051687115773068278124068594696988755504094636159714538698824820357219803557702283785014121337890625 : Rat) / 6722226780791347295162085047466578861823924529458982440624595184847710223320538246072151279974968351037029742824522141295562372374199577068658665281)
theorem q11EdgeS004G001082F01LogH6_exact : hsum (q11EdgeS004G001082F01LogY ^ 2) 6 0 = q11EdgeS004G001082F01LogH6 := by
  have hBridge1 : q11EdgeS004G001082F01LogY = N3.frac (-114727088015) (2084296167537) := rfl
  have hInt2 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114727088015 : Int) * (-114727088015 : Int) * (4344290514009425972646369 : Int) = (13162304724401556640225 : Int) * 2084296167537 * 2084296167537 := rfl
  have hBridge6 : (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) = N3.frac (13162304724401556640225) (4344290514009425972646369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F01LogY ^ 2) = (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) := pow_two q11EdgeS004G001082F01LogY
  have hBridge8 : (q11EdgeS004G001082F01LogY ^ 2) = N3.frac (13162304724401556640225) (4344290514009425972646369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G001082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G001082F01LogH5_exact : hsum (q11EdgeS004G001082F01LogY ^ 2) 5 1 = q11EdgeS004G001082F01LogH5 := by
  have hBridge1 : q11EdgeS004G001082F01LogY = N3.frac (-114727088015) (2084296167537) := rfl
  have hInt2 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114727088015 : Int) * (-114727088015 : Int) * (4344290514009425972646369 : Int) = (13162304724401556640225 : Int) * 2084296167537 * 2084296167537 := rfl
  have hBridge6 : (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) = N3.frac (13162304724401556640225) (4344290514009425972646369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F01LogY ^ 2) = (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) := pow_two q11EdgeS004G001082F01LogY
  have hBridge8 : (q11EdgeS004G001082F01LogY ^ 2) = N3.frac (13162304724401556640225) (4344290514009425972646369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13162304724401556640225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4344290514009425972646369 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G001082F01LogY ^ 2) * q11EdgeS004G001082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082F01LogY ^ 2) * q11EdgeS004G001082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082F01LogY ^ 2) * q11EdgeS004G001082F01LogH6)) = q11EdgeS004G001082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F01LogY ^ 2) 5 0 q11EdgeS004G001082F01LogH6 q11EdgeS004G001082F01LogH5 q11EdgeS004G001082F01LogH6_exact hBridge32
theorem q11EdgeS004G001082F01LogH4_exact : hsum (q11EdgeS004G001082F01LogY ^ 2) 4 2 = q11EdgeS004G001082F01LogH4 := by
  have hBridge1 : q11EdgeS004G001082F01LogY = N3.frac (-114727088015) (2084296167537) := rfl
  have hInt2 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114727088015 : Int) * (-114727088015 : Int) * (4344290514009425972646369 : Int) = (13162304724401556640225 : Int) * 2084296167537 * 2084296167537 := rfl
  have hBridge6 : (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) = N3.frac (13162304724401556640225) (4344290514009425972646369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F01LogY ^ 2) = (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) := pow_two q11EdgeS004G001082F01LogY
  have hBridge8 : (q11EdgeS004G001082F01LogY ^ 2) = N3.frac (13162304724401556640225) (4344290514009425972646369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F01LogH4 = N3.frac (591427856748435798874964) (5309688406011520633234451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47787195654103685699110059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13162304724401556640225 : Int) * (1 : Int) * (47787195654103685699110059 : Int) = (13162304724401556640225 : Int) * 4344290514009425972646369 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G001082F01LogY ^ 2) * q11EdgeS004G001082F01LogH5) = N3.frac (13162304724401556640225) (47787195654103685699110059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47787195654103685699110059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5309688406011520633234451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47787195654103685699110059 + (13162304724401556640225 : Int) * 9) * (5309688406011520633234451 : Int) = (591427856748435798874964 : Int) * 9 * 47787195654103685699110059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082F01LogY ^ 2) * q11EdgeS004G001082F01LogH5)) = N3.frac (591427856748435798874964) (5309688406011520633234451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5309688406011520633234451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5309688406011520633234451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (591427856748435798874964 : Int) * 5309688406011520633234451 = (591427856748435798874964 : Int) * 5309688406011520633234451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082F01LogY ^ 2) * q11EdgeS004G001082F01LogH5)) = q11EdgeS004G001082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F01LogY ^ 2) 4 1 q11EdgeS004G001082F01LogH5 q11EdgeS004G001082F01LogH4 q11EdgeS004G001082F01LogH5_exact hBridge32
theorem q11EdgeS004G001082F01LogH3_exact : hsum (q11EdgeS004G001082F01LogY ^ 2) 3 3 = q11EdgeS004G001082F01LogH3 := by
  have hBridge1 : q11EdgeS004G001082F01LogY = N3.frac (-114727088015) (2084296167537) := rfl
  have hInt2 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114727088015 : Int) * (-114727088015 : Int) * (4344290514009425972646369 : Int) = (13162304724401556640225 : Int) * 2084296167537 * 2084296167537 := rfl
  have hBridge6 : (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) = N3.frac (13162304724401556640225) (4344290514009425972646369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F01LogY ^ 2) = (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) := pow_two q11EdgeS004G001082F01LogY
  have hBridge8 : (q11EdgeS004G001082F01LogY ^ 2) = N3.frac (13162304724401556640225) (4344290514009425972646369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F01LogH3 = N3.frac (23121320850292837004399144016874016747395445646719) (161467802822071750475460540794385553493211436008933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F01LogH4 = N3.frac (591427856748435798874964) (5309688406011520633234451) := rfl
  have hInt19 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5309688406011520633234451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23066828974581678639351505827769364784744490858419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13162304724401556640225 : Int) * (591427856748435798874964 : Int) * (23066828974581678639351505827769364784744490858419 : Int) = (7784553673022623578234027014950280378707826900 : Int) * 4344290514009425972646369 * 5309688406011520633234451 := rfl
  have hBridge23 : ((q11EdgeS004G001082F01LogY ^ 2) * q11EdgeS004G001082F01LogH4) = N3.frac (7784553673022623578234027014950280378707826900) (23066828974581678639351505827769364784744490858419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23066828974581678639351505827769364784744490858419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (161467802822071750475460540794385553493211436008933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23066828974581678639351505827769364784744490858419 + (7784553673022623578234027014950280378707826900 : Int) * 7) * (161467802822071750475460540794385553493211436008933 : Int) = (23121320850292837004399144016874016747395445646719 : Int) * 7 * 23066828974581678639351505827769364784744490858419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082F01LogY ^ 2) * q11EdgeS004G001082F01LogH4)) = N3.frac (23121320850292837004399144016874016747395445646719) (161467802822071750475460540794385553493211436008933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (161467802822071750475460540794385553493211436008933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (161467802822071750475460540794385553493211436008933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23121320850292837004399144016874016747395445646719 : Int) * 161467802822071750475460540794385553493211436008933 = (23121320850292837004399144016874016747395445646719 : Int) * 161467802822071750475460540794385553493211436008933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082F01LogY ^ 2) * q11EdgeS004G001082F01LogH4)) = q11EdgeS004G001082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F01LogY ^ 2) 3 2 q11EdgeS004G001082F01LogH4 q11EdgeS004G001082F01LogH3 q11EdgeS004G001082F01LogH4_exact hBridge32
theorem q11EdgeS004G001082F01LogH2_exact : hsum (q11EdgeS004G001082F01LogY ^ 2) 2 4 = q11EdgeS004G001082F01LogH2 := by
  have hBridge1 : q11EdgeS004G001082F01LogY = N3.frac (-114727088015) (2084296167537) := rfl
  have hInt2 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114727088015 : Int) * (-114727088015 : Int) * (4344290514009425972646369 : Int) = (13162304724401556640225 : Int) * 2084296167537 * 2084296167537 := rfl
  have hBridge6 : (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) = N3.frac (13162304724401556640225) (4344290514009425972646369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F01LogY ^ 2) = (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) := pow_two q11EdgeS004G001082F01LogY
  have hBridge8 : (q11EdgeS004G001082F01LogY ^ 2) = N3.frac (13162304724401556640225) (4344290514009425972646369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F01LogH2 = N3.frac (702984693471181794636611232168180193927720595276103756305685172309207373152) (3507315220589353632552941843493157787634518475635416800866577884447670071385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F01LogH3 = N3.frac (23121320850292837004399144016874016747395445646719) (161467802822071750475460540794385553493211436008933) := rfl
  have hInt19 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (161467802822071750475460540794385553493211436008933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (701463044117870726510588368698631557526903695127083360173315576889534014277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13162304724401556640225 : Int) * (23121320850292837004399144016874016747395445646719 : Int) * (701463044117870726510588368698631557526903695127083360173315576889534014277 : Int) = (304329870662213625204572693909727280163380029804079226473919083934671775 : Int) * 4344290514009425972646369 * 161467802822071750475460540794385553493211436008933 := rfl
  have hBridge23 : ((q11EdgeS004G001082F01LogY ^ 2) * q11EdgeS004G001082F01LogH3) = N3.frac (304329870662213625204572693909727280163380029804079226473919083934671775) (701463044117870726510588368698631557526903695127083360173315576889534014277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (701463044117870726510588368698631557526903695127083360173315576889534014277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3507315220589353632552941843493157787634518475635416800866577884447670071385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 701463044117870726510588368698631557526903695127083360173315576889534014277 + (304329870662213625204572693909727280163380029804079226473919083934671775 : Int) * 5) * (3507315220589353632552941843493157787634518475635416800866577884447670071385 : Int) = (702984693471181794636611232168180193927720595276103756305685172309207373152 : Int) * 5 * 701463044117870726510588368698631557526903695127083360173315576889534014277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082F01LogY ^ 2) * q11EdgeS004G001082F01LogH3)) = N3.frac (702984693471181794636611232168180193927720595276103756305685172309207373152) (3507315220589353632552941843493157787634518475635416800866577884447670071385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3507315220589353632552941843493157787634518475635416800866577884447670071385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3507315220589353632552941843493157787634518475635416800866577884447670071385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (702984693471181794636611232168180193927720595276103756305685172309207373152 : Int) * 3507315220589353632552941843493157787634518475635416800866577884447670071385 = (702984693471181794636611232168180193927720595276103756305685172309207373152 : Int) * 3507315220589353632552941843493157787634518475635416800866577884447670071385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082F01LogY ^ 2) * q11EdgeS004G001082F01LogH3)) = q11EdgeS004G001082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F01LogY ^ 2) 2 3 q11EdgeS004G001082F01LogH3 q11EdgeS004G001082F01LogH2 q11EdgeS004G001082F01LogH3_exact hBridge32
theorem q11EdgeS004G001082F01LogH1_exact : hsum (q11EdgeS004G001082F01LogY ^ 2) 1 5 = q11EdgeS004G001082F01LogH1 := by
  have hBridge1 : q11EdgeS004G001082F01LogY = N3.frac (-114727088015) (2084296167537) := rfl
  have hInt2 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114727088015 : Int) * (-114727088015 : Int) * (4344290514009425972646369 : Int) = (13162304724401556640225 : Int) * 2084296167537 * 2084296167537 := rfl
  have hBridge6 : (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) = N3.frac (13162304724401556640225) (4344290514009425972646369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F01LogY ^ 2) = (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) := pow_two q11EdgeS004G001082F01LogY
  have hBridge8 : (q11EdgeS004G001082F01LogY ^ 2) = N3.frac (13162304724401556640225) (4344290514009425972646369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F01LogH1 = N3.frac (1017636995913558632094520014770210648304028902730338494987684246565729761562006016913573347503717911) (3047359248489441266524531151227332047435974493319067030772251895319897576310702079208133813518210213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F01LogH2 = N3.frac (702984693471181794636611232168180193927720595276103756305685172309207373152) (3507315220589353632552941843493157787634518475635416800866577884447670071385) := rfl
  have hInt19 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3507315220589353632552941843493157787634518475635416800866577884447670071385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3047359248489441266524531151227332047435974493319067030772251895319897576310702079208133813518210213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13162304724401556640225 : Int) * (702984693471181794636611232168180193927720595276103756305685172309207373152 : Int) * (3047359248489441266524531151227332047435974493319067030772251895319897576310702079208133813518210213 : Int) = (1850579750411543253009631027766632492037404957316151396933614792430569458438657177528742997647840 : Int) * 4344290514009425972646369 * 3507315220589353632552941843493157787634518475635416800866577884447670071385 := rfl
  have hBridge23 : ((q11EdgeS004G001082F01LogY ^ 2) * q11EdgeS004G001082F01LogH2) = N3.frac (1850579750411543253009631027766632492037404957316151396933614792430569458438657177528742997647840) (3047359248489441266524531151227332047435974493319067030772251895319897576310702079208133813518210213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3047359248489441266524531151227332047435974493319067030772251895319897576310702079208133813518210213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3047359248489441266524531151227332047435974493319067030772251895319897576310702079208133813518210213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3047359248489441266524531151227332047435974493319067030772251895319897576310702079208133813518210213 + (1850579750411543253009631027766632492037404957316151396933614792430569458438657177528742997647840 : Int) * 3) * (3047359248489441266524531151227332047435974493319067030772251895319897576310702079208133813518210213 : Int) = (1017636995913558632094520014770210648304028902730338494987684246565729761562006016913573347503717911 : Int) * 3 * 3047359248489441266524531151227332047435974493319067030772251895319897576310702079208133813518210213 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082F01LogY ^ 2) * q11EdgeS004G001082F01LogH2)) = N3.frac (1017636995913558632094520014770210648304028902730338494987684246565729761562006016913573347503717911) (3047359248489441266524531151227332047435974493319067030772251895319897576310702079208133813518210213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3047359248489441266524531151227332047435974493319067030772251895319897576310702079208133813518210213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3047359248489441266524531151227332047435974493319067030772251895319897576310702079208133813518210213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1017636995913558632094520014770210648304028902730338494987684246565729761562006016913573347503717911 : Int) * 3047359248489441266524531151227332047435974493319067030772251895319897576310702079208133813518210213 = (1017636995913558632094520014770210648304028902730338494987684246565729761562006016913573347503717911 : Int) * 3047359248489441266524531151227332047435974493319067030772251895319897576310702079208133813518210213 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082F01LogY ^ 2) * q11EdgeS004G001082F01LogH2)) = q11EdgeS004G001082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F01LogY ^ 2) 1 4 q11EdgeS004G001082F01LogH2 q11EdgeS004G001082F01LogH1 q11EdgeS004G001082F01LogH2_exact hBridge32
theorem q11EdgeS004G001082F01LogH0_exact : hsum (q11EdgeS004G001082F01LogY ^ 2) 0 6 = q11EdgeS004G001082F01LogH0 := by
  have hBridge1 : q11EdgeS004G001082F01LogY = N3.frac (-114727088015) (2084296167537) := rfl
  have hInt2 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114727088015 : Int) * (-114727088015 : Int) * (4344290514009425972646369 : Int) = (13162304724401556640225 : Int) * 2084296167537 * 2084296167537 := rfl
  have hBridge6 : (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) = N3.frac (13162304724401556640225) (4344290514009425972646369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F01LogY ^ 2) = (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) := pow_two q11EdgeS004G001082F01LogY
  have hBridge8 : (q11EdgeS004G001082F01LogY ^ 2) = N3.frac (13162304724401556640225) (4344290514009425972646369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F01LogH0 = N3.frac (13252008324230611688614503883798924416853505652251461388461130248162703181679555210660187855166867167233119008786841368736572) (13238613875991572848242587494335174501151093286873472832649923113427086458573636130307171775311135438327977597867804053166597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F01LogH1 = N3.frac (1017636995913558632094520014770210648304028902730338494987684246565729761562006016913573347503717911) (3047359248489441266524531151227332047435974493319067030772251895319897576310702079208133813518210213) := rfl
  have hInt19 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3047359248489441266524531151227332047435974493319067030772251895319897576310702079208133813518210213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13238613875991572848242587494335174501151093286873472832649923113427086458573636130307171775311135438327977597867804053166597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13162304724401556640225 : Int) * (1017636995913558632094520014770210648304028902730338494987684246565729761562006016913573347503717911 : Int) * (13238613875991572848242587494335174501151093286873472832649923113427086458573636130307171775311135438327977597867804053166597 : Int) = (13394448239038840371916389463749915702412365377988555811207134735616723105919080353016079855731728905141410919037315569975 : Int) * 4344290514009425972646369 * 3047359248489441266524531151227332047435974493319067030772251895319897576310702079208133813518210213 := rfl
  have hBridge23 : ((q11EdgeS004G001082F01LogY ^ 2) * q11EdgeS004G001082F01LogH1) = N3.frac (13394448239038840371916389463749915702412365377988555811207134735616723105919080353016079855731728905141410919037315569975) (13238613875991572848242587494335174501151093286873472832649923113427086458573636130307171775311135438327977597867804053166597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13238613875991572848242587494335174501151093286873472832649923113427086458573636130307171775311135438327977597867804053166597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13238613875991572848242587494335174501151093286873472832649923113427086458573636130307171775311135438327977597867804053166597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13238613875991572848242587494335174501151093286873472832649923113427086458573636130307171775311135438327977597867804053166597 + (13394448239038840371916389463749915702412365377988555811207134735616723105919080353016079855731728905141410919037315569975 : Int) * 1) * (13238613875991572848242587494335174501151093286873472832649923113427086458573636130307171775311135438327977597867804053166597 : Int) = (13252008324230611688614503883798924416853505652251461388461130248162703181679555210660187855166867167233119008786841368736572 : Int) * 1 * 13238613875991572848242587494335174501151093286873472832649923113427086458573636130307171775311135438327977597867804053166597 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082F01LogY ^ 2) * q11EdgeS004G001082F01LogH1)) = N3.frac (13252008324230611688614503883798924416853505652251461388461130248162703181679555210660187855166867167233119008786841368736572) (13238613875991572848242587494335174501151093286873472832649923113427086458573636130307171775311135438327977597867804053166597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13238613875991572848242587494335174501151093286873472832649923113427086458573636130307171775311135438327977597867804053166597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13238613875991572848242587494335174501151093286873472832649923113427086458573636130307171775311135438327977597867804053166597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13252008324230611688614503883798924416853505652251461388461130248162703181679555210660187855166867167233119008786841368736572 : Int) * 13238613875991572848242587494335174501151093286873472832649923113427086458573636130307171775311135438327977597867804053166597 = (13252008324230611688614503883798924416853505652251461388461130248162703181679555210660187855166867167233119008786841368736572 : Int) * 13238613875991572848242587494335174501151093286873472832649923113427086458573636130307171775311135438327977597867804053166597 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082F01LogY ^ 2) * q11EdgeS004G001082F01LogH1)) = q11EdgeS004G001082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F01LogY ^ 2) 0 5 q11EdgeS004G001082F01LogH1 q11EdgeS004G001082F01LogH0 q11EdgeS004G001082F01LogH1_exact hBridge32
theorem q11EdgeS004G001082F01LogP0_exact : (q11EdgeS004G001082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G001082F01LogP0 := by
  have hBridge1 : q11EdgeS004G001082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G001082F01LogP1_exact : (q11EdgeS004G001082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G001082F01LogP1 := by
  have hBridge1 : q11EdgeS004G001082F01LogP1 = N3.frac (13162304724401556640225) (4344290514009425972646369) := rfl
  have hBridge2 : q11EdgeS004G001082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082F01LogY = N3.frac (-114727088015) (2084296167537) := rfl
  have hInt4 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114727088015 : Int) * (-114727088015 : Int) * (4344290514009425972646369 : Int) = (13162304724401556640225 : Int) * 2084296167537 * 2084296167537 := rfl
  have hBridge8 : (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) = N3.frac (13162304724401556640225) (4344290514009425972646369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F01LogY ^ 2) = (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) := pow_two q11EdgeS004G001082F01LogY
  have hBridge10 : (q11EdgeS004G001082F01LogY ^ 2) = N3.frac (13162304724401556640225) (4344290514009425972646369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13162304724401556640225 : Int) * (4344290514009425972646369 : Int) = (13162304724401556640225 : Int) * 1 * 4344290514009425972646369 := rfl
  have hBridge15 : (q11EdgeS004G001082F01LogP0 * (q11EdgeS004G001082F01LogY ^ 2)) = N3.frac (13162304724401556640225) (4344290514009425972646369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13162304724401556640225 : Int) * 4344290514009425972646369 = (13162304724401556640225 : Int) * 4344290514009425972646369 := rfl
  have hBridge19 : (q11EdgeS004G001082F01LogP0 * (q11EdgeS004G001082F01LogY ^ 2)) = q11EdgeS004G001082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F01LogY ^ 2) 0 q11EdgeS004G001082F01LogP0 q11EdgeS004G001082F01LogP1 q11EdgeS004G001082F01LogP0_exact hBridge19
theorem q11EdgeS004G001082F01LogP2_exact : (q11EdgeS004G001082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G001082F01LogP2 := by
  have hBridge1 : q11EdgeS004G001082F01LogP2 = N3.frac (173246265658003537901335419581108790088050625) (18872860070112282523105777495447662096609128884161) := rfl
  have hBridge2 : q11EdgeS004G001082F01LogP1 = N3.frac (13162304724401556640225) (4344290514009425972646369) := rfl
  have hBridge3 : q11EdgeS004G001082F01LogY = N3.frac (-114727088015) (2084296167537) := rfl
  have hInt4 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114727088015 : Int) * (-114727088015 : Int) * (4344290514009425972646369 : Int) = (13162304724401556640225 : Int) * 2084296167537 * 2084296167537 := rfl
  have hBridge8 : (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) = N3.frac (13162304724401556640225) (4344290514009425972646369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F01LogY ^ 2) = (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) := pow_two q11EdgeS004G001082F01LogY
  have hBridge10 : (q11EdgeS004G001082F01LogY ^ 2) = N3.frac (13162304724401556640225) (4344290514009425972646369) := hBridge9.trans hBridge8
  have hInt11 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18872860070112282523105777495447662096609128884161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13162304724401556640225 : Int) * (13162304724401556640225 : Int) * (18872860070112282523105777495447662096609128884161 : Int) = (173246265658003537901335419581108790088050625 : Int) * 4344290514009425972646369 * 4344290514009425972646369 := rfl
  have hBridge15 : (q11EdgeS004G001082F01LogP1 * (q11EdgeS004G001082F01LogY ^ 2)) = N3.frac (173246265658003537901335419581108790088050625) (18872860070112282523105777495447662096609128884161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18872860070112282523105777495447662096609128884161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18872860070112282523105777495447662096609128884161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (173246265658003537901335419581108790088050625 : Int) * 18872860070112282523105777495447662096609128884161 = (173246265658003537901335419581108790088050625 : Int) * 18872860070112282523105777495447662096609128884161 := rfl
  have hBridge19 : (q11EdgeS004G001082F01LogP1 * (q11EdgeS004G001082F01LogY ^ 2)) = q11EdgeS004G001082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F01LogY ^ 2) 1 q11EdgeS004G001082F01LogP1 q11EdgeS004G001082F01LogP2 q11EdgeS004G001082F01LogP1_exact hBridge19
theorem q11EdgeS004G001082F01LogP3_exact : (q11EdgeS004G001082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G001082F01LogP3 := by
  have hBridge1 : q11EdgeS004G001082F01LogP3 = N3.frac (2280320140955267123696615938621774027561653840016624890894711390625) (81989186974816058942796043094645246983664068261607145994283638857218261409) := rfl
  have hBridge2 : q11EdgeS004G001082F01LogP2 = N3.frac (173246265658003537901335419581108790088050625) (18872860070112282523105777495447662096609128884161) := rfl
  have hBridge3 : q11EdgeS004G001082F01LogY = N3.frac (-114727088015) (2084296167537) := rfl
  have hInt4 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114727088015 : Int) * (-114727088015 : Int) * (4344290514009425972646369 : Int) = (13162304724401556640225 : Int) * 2084296167537 * 2084296167537 := rfl
  have hBridge8 : (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) = N3.frac (13162304724401556640225) (4344290514009425972646369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F01LogY ^ 2) = (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) := pow_two q11EdgeS004G001082F01LogY
  have hBridge10 : (q11EdgeS004G001082F01LogY ^ 2) = N3.frac (13162304724401556640225) (4344290514009425972646369) := hBridge9.trans hBridge8
  have hInt11 : (18872860070112282523105777495447662096609128884161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81989186974816058942796043094645246983664068261607145994283638857218261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (173246265658003537901335419581108790088050625 : Int) * (13162304724401556640225 : Int) * (81989186974816058942796043094645246983664068261607145994283638857218261409 : Int) = (2280320140955267123696615938621774027561653840016624890894711390625 : Int) * 18872860070112282523105777495447662096609128884161 * 4344290514009425972646369 := rfl
  have hBridge15 : (q11EdgeS004G001082F01LogP2 * (q11EdgeS004G001082F01LogY ^ 2)) = N3.frac (2280320140955267123696615938621774027561653840016624890894711390625) (81989186974816058942796043094645246983664068261607145994283638857218261409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (81989186974816058942796043094645246983664068261607145994283638857218261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (81989186974816058942796043094645246983664068261607145994283638857218261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2280320140955267123696615938621774027561653840016624890894711390625 : Int) * 81989186974816058942796043094645246983664068261607145994283638857218261409 = (2280320140955267123696615938621774027561653840016624890894711390625 : Int) * 81989186974816058942796043094645246983664068261607145994283638857218261409 := rfl
  have hBridge19 : (q11EdgeS004G001082F01LogP2 * (q11EdgeS004G001082F01LogY ^ 2)) = q11EdgeS004G001082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F01LogY ^ 2) 2 q11EdgeS004G001082F01LogP2 q11EdgeS004G001082F01LogP3 q11EdgeS004G001082F01LogP2_exact hBridge19
theorem q11EdgeS004G001082F01LogP4_exact : (q11EdgeS004G001082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G001082F01LogP4 := by
  have hBridge1 : q11EdgeS004G001082F01LogP4 = N3.frac (30014268564443536029353255799944082910750406935240386305000989872771834312740412562890625) (356184847226038589593776368325272576973035979738592250350003468284143872555796346920431224956673921) := rfl
  have hBridge2 : q11EdgeS004G001082F01LogP3 = N3.frac (2280320140955267123696615938621774027561653840016624890894711390625) (81989186974816058942796043094645246983664068261607145994283638857218261409) := rfl
  have hBridge3 : q11EdgeS004G001082F01LogY = N3.frac (-114727088015) (2084296167537) := rfl
  have hInt4 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114727088015 : Int) * (-114727088015 : Int) * (4344290514009425972646369 : Int) = (13162304724401556640225 : Int) * 2084296167537 * 2084296167537 := rfl
  have hBridge8 : (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) = N3.frac (13162304724401556640225) (4344290514009425972646369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F01LogY ^ 2) = (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) := pow_two q11EdgeS004G001082F01LogY
  have hBridge10 : (q11EdgeS004G001082F01LogY ^ 2) = N3.frac (13162304724401556640225) (4344290514009425972646369) := hBridge9.trans hBridge8
  have hInt11 : (81989186974816058942796043094645246983664068261607145994283638857218261409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (356184847226038589593776368325272576973035979738592250350003468284143872555796346920431224956673921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2280320140955267123696615938621774027561653840016624890894711390625 : Int) * (13162304724401556640225 : Int) * (356184847226038589593776368325272576973035979738592250350003468284143872555796346920431224956673921 : Int) = (30014268564443536029353255799944082910750406935240386305000989872771834312740412562890625 : Int) * 81989186974816058942796043094645246983664068261607145994283638857218261409 * 4344290514009425972646369 := rfl
  have hBridge15 : (q11EdgeS004G001082F01LogP3 * (q11EdgeS004G001082F01LogY ^ 2)) = N3.frac (30014268564443536029353255799944082910750406935240386305000989872771834312740412562890625) (356184847226038589593776368325272576973035979738592250350003468284143872555796346920431224956673921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (356184847226038589593776368325272576973035979738592250350003468284143872555796346920431224956673921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (356184847226038589593776368325272576973035979738592250350003468284143872555796346920431224956673921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30014268564443536029353255799944082910750406935240386305000989872771834312740412562890625 : Int) * 356184847226038589593776368325272576973035979738592250350003468284143872555796346920431224956673921 = (30014268564443536029353255799944082910750406935240386305000989872771834312740412562890625 : Int) * 356184847226038589593776368325272576973035979738592250350003468284143872555796346920431224956673921 := rfl
  have hBridge19 : (q11EdgeS004G001082F01LogP3 * (q11EdgeS004G001082F01LogY ^ 2)) = q11EdgeS004G001082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F01LogY ^ 2) 3 q11EdgeS004G001082F01LogP3 q11EdgeS004G001082F01LogP4 q11EdgeS004G001082F01LogP3_exact hBridge19
theorem q11EdgeS004G001082F01LogP5_exact : (q11EdgeS004G001082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G001082F01LogP5 := by
  have hBridge1 : q11EdgeS004G001082F01LogP5 = N3.frac (395056948925232281553969341705050231810708292265146670680366102504428173357337933656878632514147240889150390625) (1547370453037976047197185551285929487147530384180016305114926078192776339313801625620318778932470375908464914036496577642849) := rfl
  have hBridge2 : q11EdgeS004G001082F01LogP4 = N3.frac (30014268564443536029353255799944082910750406935240386305000989872771834312740412562890625) (356184847226038589593776368325272576973035979738592250350003468284143872555796346920431224956673921) := rfl
  have hBridge3 : q11EdgeS004G001082F01LogY = N3.frac (-114727088015) (2084296167537) := rfl
  have hInt4 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114727088015 : Int) * (-114727088015 : Int) * (4344290514009425972646369 : Int) = (13162304724401556640225 : Int) * 2084296167537 * 2084296167537 := rfl
  have hBridge8 : (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) = N3.frac (13162304724401556640225) (4344290514009425972646369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F01LogY ^ 2) = (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) := pow_two q11EdgeS004G001082F01LogY
  have hBridge10 : (q11EdgeS004G001082F01LogY ^ 2) = N3.frac (13162304724401556640225) (4344290514009425972646369) := hBridge9.trans hBridge8
  have hInt11 : (356184847226038589593776368325272576973035979738592250350003468284143872555796346920431224956673921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1547370453037976047197185551285929487147530384180016305114926078192776339313801625620318778932470375908464914036496577642849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30014268564443536029353255799944082910750406935240386305000989872771834312740412562890625 : Int) * (13162304724401556640225 : Int) * (1547370453037976047197185551285929487147530384180016305114926078192776339313801625620318778932470375908464914036496577642849 : Int) = (395056948925232281553969341705050231810708292265146670680366102504428173357337933656878632514147240889150390625 : Int) * 356184847226038589593776368325272576973035979738592250350003468284143872555796346920431224956673921 * 4344290514009425972646369 := rfl
  have hBridge15 : (q11EdgeS004G001082F01LogP4 * (q11EdgeS004G001082F01LogY ^ 2)) = N3.frac (395056948925232281553969341705050231810708292265146670680366102504428173357337933656878632514147240889150390625) (1547370453037976047197185551285929487147530384180016305114926078192776339313801625620318778932470375908464914036496577642849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1547370453037976047197185551285929487147530384180016305114926078192776339313801625620318778932470375908464914036496577642849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1547370453037976047197185551285929487147530384180016305114926078192776339313801625620318778932470375908464914036496577642849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (395056948925232281553969341705050231810708292265146670680366102504428173357337933656878632514147240889150390625 : Int) * 1547370453037976047197185551285929487147530384180016305114926078192776339313801625620318778932470375908464914036496577642849 = (395056948925232281553969341705050231810708292265146670680366102504428173357337933656878632514147240889150390625 : Int) * 1547370453037976047197185551285929487147530384180016305114926078192776339313801625620318778932470375908464914036496577642849 := rfl
  have hBridge19 : (q11EdgeS004G001082F01LogP4 * (q11EdgeS004G001082F01LogY ^ 2)) = q11EdgeS004G001082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F01LogY ^ 2) 4 q11EdgeS004G001082F01LogP4 q11EdgeS004G001082F01LogP5 q11EdgeS004G001082F01LogP4_exact hBridge19
theorem q11EdgeS004G001082F01LogP6_exact : (q11EdgeS004G001082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G001082F01LogP6 := by
  have hBridge1 : q11EdgeS004G001082F01LogP6 = N3.frac (5199859945246249323403064426984076051687115773068278124068594696988755504094636159714538698824820357219803557702283785014121337890625) (6722226780791347295162085047466578861823924529458982440624595184847710223320538246072151279974968351037029742824522141295562372374199577068658665281) := rfl
  have hBridge2 : q11EdgeS004G001082F01LogP5 = N3.frac (395056948925232281553969341705050231810708292265146670680366102504428173357337933656878632514147240889150390625) (1547370453037976047197185551285929487147530384180016305114926078192776339313801625620318778932470375908464914036496577642849) := rfl
  have hBridge3 : q11EdgeS004G001082F01LogY = N3.frac (-114727088015) (2084296167537) := rfl
  have hInt4 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114727088015 : Int) * (-114727088015 : Int) * (4344290514009425972646369 : Int) = (13162304724401556640225 : Int) * 2084296167537 * 2084296167537 := rfl
  have hBridge8 : (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) = N3.frac (13162304724401556640225) (4344290514009425972646369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F01LogY ^ 2) = (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) := pow_two q11EdgeS004G001082F01LogY
  have hBridge10 : (q11EdgeS004G001082F01LogY ^ 2) = N3.frac (13162304724401556640225) (4344290514009425972646369) := hBridge9.trans hBridge8
  have hInt11 : (1547370453037976047197185551285929487147530384180016305114926078192776339313801625620318778932470375908464914036496577642849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6722226780791347295162085047466578861823924529458982440624595184847710223320538246072151279974968351037029742824522141295562372374199577068658665281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (395056948925232281553969341705050231810708292265146670680366102504428173357337933656878632514147240889150390625 : Int) * (13162304724401556640225 : Int) * (6722226780791347295162085047466578861823924529458982440624595184847710223320538246072151279974968351037029742824522141295562372374199577068658665281 : Int) = (5199859945246249323403064426984076051687115773068278124068594696988755504094636159714538698824820357219803557702283785014121337890625 : Int) * 1547370453037976047197185551285929487147530384180016305114926078192776339313801625620318778932470375908464914036496577642849 * 4344290514009425972646369 := rfl
  have hBridge15 : (q11EdgeS004G001082F01LogP5 * (q11EdgeS004G001082F01LogY ^ 2)) = N3.frac (5199859945246249323403064426984076051687115773068278124068594696988755504094636159714538698824820357219803557702283785014121337890625) (6722226780791347295162085047466578861823924529458982440624595184847710223320538246072151279974968351037029742824522141295562372374199577068658665281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6722226780791347295162085047466578861823924529458982440624595184847710223320538246072151279974968351037029742824522141295562372374199577068658665281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6722226780791347295162085047466578861823924529458982440624595184847710223320538246072151279974968351037029742824522141295562372374199577068658665281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5199859945246249323403064426984076051687115773068278124068594696988755504094636159714538698824820357219803557702283785014121337890625 : Int) * 6722226780791347295162085047466578861823924529458982440624595184847710223320538246072151279974968351037029742824522141295562372374199577068658665281 = (5199859945246249323403064426984076051687115773068278124068594696988755504094636159714538698824820357219803557702283785014121337890625 : Int) * 6722226780791347295162085047466578861823924529458982440624595184847710223320538246072151279974968351037029742824522141295562372374199577068658665281 := rfl
  have hBridge19 : (q11EdgeS004G001082F01LogP5 * (q11EdgeS004G001082F01LogY ^ 2)) = q11EdgeS004G001082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F01LogY ^ 2) 5 q11EdgeS004G001082F01LogP5 q11EdgeS004G001082F01LogP6 q11EdgeS004G001082F01LogP5_exact hBridge19
def q11EdgeS004G001082F01LogPositive : QI := ⟨((2927328996511 : Rat) / 1099511627776), ((2927328996513 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G001082F01LogPositive_exact : logPos q11EdgeS004G001082F01LogArgument q11EdgeS004G001082F01LogK = q11EdgeS004G001082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G001082F01LogArgument q11EdgeS004G001082F01LogK q11EdgeS004G001082F01LogDown q11EdgeS004G001082F01LogUp q11EdgeS004G001082F01LogY q11EdgeS004G001082F01LogH0 q11EdgeS004G001082F01LogP6 q11EdgeS004G001082F01LogPositive
    q11EdgeS004G001082F01LogDown_exact q11EdgeS004G001082F01LogUp_exact q11EdgeS004G001082F01LogY_exact q11EdgeS004G001082F01LogH0_exact q11EdgeS004G001082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F01LogDown = N3.frac (984784539761) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G001082F01LogUp = N3.frac (492392269881) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G001082F01LogY = N3.frac (-114727088015) (2084296167537) := rfl
  have hBridge7 : q11EdgeS004G001082F01LogH0 = N3.frac (13252008324230611688614503883798924416853505652251461388461130248162703181679555210660187855166867167233119008786841368736572) (13238613875991572848242587494335174501151093286873472832649923113427086458573636130307171775311135438327977597867804053166597) := rfl
  have hBridge8 : q11EdgeS004G001082F01LogP6 = N3.frac (5199859945246249323403064426984076051687115773068278124068594696988755504094636159714538698824820357219803557702283785014121337890625) (6722226780791347295162085047466578861823924529458982440624595184847710223320538246072151279974968351037029742824522141295562372374199577068658665281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (984784539761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 984784539760 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G001082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2084296167537 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2084296167536 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-114727088015 : Int) * 1 < (0 : Int) * 2084296167537 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114727088014 rfl
  have hBridge16 : q11EdgeS004G001082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G001082F01LogY) = N3.frac (114727088015) (2084296167537) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-114727088015) (2084296167537))
  have hInt18 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13238613875991572848242587494335174501151093286873472832649923113427086458573636130307171775311135438327977597867804053166597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27593192165231384263300772420111207910483349532807947934121922109293791251492979501905993265866536069866948326479855330777213116084161589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-114727088015 : Int) * (13252008324230611688614503883798924416853505652251461388461130248162703181679555210660187855166867167233119008786841368736572 : Int) * (27593192165231384263300772420111207910483349532807947934121922109293791251492979501905993265866536069866948326479855330777213116084161589 : Int) = (-1520364325389518044356963960482158534134684692327153393626354195387341239964870866179463238316163242006967768544057508084883765193384580 : Int) * 2084296167537 * 13238613875991572848242587494335174501151093286873472832649923113427086458573636130307171775311135438327977597867804053166597 := rfl
  have hBridge22 : (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogH0) = N3.frac (-1520364325389518044356963960482158534134684692327153393626354195387341239964870866179463238316163242006967768544057508084883765193384580) (27593192165231384263300772420111207910483349532807947934121922109293791251492979501905993265866536069866948326479855330777213116084161589) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27593192165231384263300772420111207910483349532807947934121922109293791251492979501905993265866536069866948326479855330777213116084161589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27593192165231384263300772420111207910483349532807947934121922109293791251492979501905993265866536069866948326479855330777213116084161589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1520364325389518044356963960482158534134684692327153393626354195387341239964870866179463238316163242006967768544057508084883765193384580 : Int) * (27593192165231384263300772420111207910483349532807947934121922109293791251492979501905993265866536069866948326479855330777213116084161589 : Int) = (-3040728650779036088713927920964317068269369384654306787252708390774682479929741732358926476632326484013935537088115016169767530386769160 : Int) * 1 * 27593192165231384263300772420111207910483349532807947934121922109293791251492979501905993265866536069866948326479855330777213116084161589 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogH0)) = N3.frac (-3040728650779036088713927920964317068269369384654306787252708390774682479929741732358926476632326484013935537088115016169767530386769160) (27593192165231384263300772420111207910483349532807947934121922109293791251492979501905993265866536069866948326479855330777213116084161589) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6722226780791347295162085047466578861823924529458982440624595184847710223320538246072151279974968351037029742824522141295562372374199577068658665281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14011111516517990175357105005664643052792381374448083157033622400320146511456932268588216756436715627359349572541032224605741456724687862142171524762393981182897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114727088015 : Int) * (5199859945246249323403064426984076051687115773068278124068594696988755504094636159714538698824820357219803557702283785014121337890625 : Int) * (14011111516517990175357105005664643052792381374448083157033622400320146511456932268588216756436715627359349572541032224605741456724687862142171524762393981182897 : Int) = (596564789603939526974697571835317634185361420538299110944516753698791208183581015584971478575198742189320143465520042969822436750067288818359375 : Int) * 2084296167537 * 6722226780791347295162085047466578861823924529458982440624595184847710223320538246072151279974968351037029742824522141295562372374199577068658665281 := rfl
  have hBridge32 : ((-q11EdgeS004G001082F01LogY) * q11EdgeS004G001082F01LogP6) = N3.frac (596564789603939526974697571835317634185361420538299110944516753698791208183581015584971478575198742189320143465520042969822436750067288818359375) (14011111516517990175357105005664643052792381374448083157033622400320146511456932268588216756436715627359349572541032224605741456724687862142171524762393981182897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2084296167537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-114727088015 : Int) * (-114727088015 : Int) * (4344290514009425972646369 : Int) = (13162304724401556640225 : Int) * 2084296167537 * 2084296167537 := rfl
  have hBridge37 : (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) = N3.frac (13162304724401556640225) (4344290514009425972646369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G001082F01LogY ^ 2) = (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogY) := pow_two q11EdgeS004G001082F01LogY
  have hBridge39 : (q11EdgeS004G001082F01LogY ^ 2) = N3.frac (13162304724401556640225) (4344290514009425972646369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4344290514009425972646369 - (13162304724401556640225 : Int) * 1) * (4344290514009425972646369 : Int) = (4331128209285024416006144 : Int) * 1 * 4344290514009425972646369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G001082F01LogY ^ 2)) = N3.frac (4331128209285024416006144) (4344290514009425972646369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14011111516517990175357105005664643052792381374448083157033622400320146511456932268588216756436715627359349572541032224605741456724687862142171524762393981182897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4344290514009425972646369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (13968660736876695297374927017100445897794400657098267670770633578341140226078489311628235328264239170959998524168836404142171016632811985936818038431898740457472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4331128209285024416006144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (596564789603939526974697571835317634185361420538299110944516753698791208183581015584971478575198742189320143465520042969822436750067288818359375 : Int) * 4344290514009425972646369 * (13968660736876695297374927017100445897794400657098267670770633578341140226078489311628235328264239170959998524168836404142171016632811985936818038431898740457472 : Int) = (596564789603939526974697571835317634185361420538299110944516753698791208183581015584971478575198742189320143465520042969822436750067288818359375 : Int) * 14011111516517990175357105005664643052792381374448083157033622400320146511456932268588216756436715627359349572541032224605741456724687862142171524762393981182897 * (4331128209285024416006144 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G001082F01LogY) * q11EdgeS004G001082F01LogP6) / ((1 : Rat) - (q11EdgeS004G001082F01LogY ^ 2))) = N3.frac (596564789603939526974697571835317634185361420538299110944516753698791208183581015584971478575198742189320143465520042969822436750067288818359375) (13968660736876695297374927017100445897794400657098267670770633578341140226078489311628235328264239170959998524168836404142171016632811985936818038431898740457472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (13968660736876695297374927017100445897794400657098267670770633578341140226078489311628235328264239170959998524168836404142171016632811985936818038431898740457472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6984330368438347648687463508550222948897200328549133835385316789170570113039244655814117664132119585479999262084418202071085508316405992968409019215949370228736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (596564789603939526974697571835317634185361420538299110944516753698791208183581015584971478575198742189320143465520042969822436750067288818359375 : Int) * (6984330368438347648687463508550222948897200328549133835385316789170570113039244655814117664132119585479999262084418202071085508316405992968409019215949370228736 : Int) = (596564789603939526974697571835317634185361420538299110944516753698791208183581015584971478575198742189320143465520042969822436750067288818359375 : Int) * 1 * 13968660736876695297374927017100445897794400657098267670770633578341140226078489311628235328264239170959998524168836404142171016632811985936818038431898740457472 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G001082F01LogY) * q11EdgeS004G001082F01LogP6) / ((1 : Rat) - (q11EdgeS004G001082F01LogY ^ 2)))) = N3.frac (596564789603939526974697571835317634185361420538299110944516753698791208183581015584971478575198742189320143465520042969822436750067288818359375) (6984330368438347648687463508550222948897200328549133835385316789170570113039244655814117664132119585479999262084418202071085508316405992968409019215949370228736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G001082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G001082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G001082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G001082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((492392269881 : Int) * 1099511627776 - (984784539761 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G001082F01LogUp - q11EdgeS004G001082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (984784539761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (984784539761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (984784539761 : Int) = (1 : Int) * 1099511627776 * (984784539761 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G001082F01LogUp - q11EdgeS004G001082F01LogDown) / q11EdgeS004G001082F01LogDown) = N3.frac (1) (984784539761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (27593192165231384263300772420111207910483349532807947934121922109293791251492979501905993265866536069866948326479855330777213116084161589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6984330368438347648687463508550222948897200328549133835385316789170570113039244655814117664132119585479999262084418202071085508316405992968409019215949370228736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (48890312579068433540812244559851560642280402299843936847697217524193990791274712590698823648924837098359994834590927414497598558214841950778863134511645591601152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3040728650779036088713927920964317068269369384654306787252708390774682479929741732358926476632326484013935537088115016169767530386769160 : Int) * 6984330368438347648687463508550222948897200328549133835385316789170570113039244655814117664132119585479999262084418202071085508316405992968409019215949370228736 - (596564789603939526974697571835317634185361420538299110944516753698791208183581015584971478575198742189320143465520042969822436750067288818359375 : Int) * 27593192165231384263300772420111207910483349532807947934121922109293791251492979501905993265866536069866948326479855330777213116084161589) * (48890312579068433540812244559851560642280402299843936847697217524193990791274712590698823648924837098359994834590927414497598558214841950778863134511645591601152 : Int) = (-5387639578433298468599630965515891835675133028767693101577429392693990406897895687536702978256714271947123276755177821725824851420027908575125142787501811582505 : Int) * 27593192165231384263300772420111207910483349532807947934121922109293791251492979501905993265866536069866948326479855330777213116084161589 * 6984330368438347648687463508550222948897200328549133835385316789170570113039244655814117664132119585479999262084418202071085508316405992968409019215949370228736 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082F01LogY) * q11EdgeS004G001082F01LogP6) / ((1 : Rat) - (q11EdgeS004G001082F01LogY ^ 2))))) = N3.frac (-5387639578433298468599630965515891835675133028767693101577429392693990406897895687536702978256714271947123276755177821725824851420027908575125142787501811582505) (48890312579068433540812244559851560642280402299843936847697217524193990791274712590698823648924837098359994834590927414497598558214841950778863134511645591601152) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G001082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (48890312579068433540812244559851560642280402299843936847697217524193990791274712590698823648924837098359994834590927414497598558214841950778863134511645591601152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (23312717713865486879736063270498066254749489927217453407143219720932956119191509528493320297682207631282803933425391871689605025393887496365958754783461376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5387639578433298468599630965515891835675133028767693101577429392693990406897895687536702978256714271947123276755177821725824851420027908575125142787501811582505 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 48890312579068433540812244559851560642280402299843936847697217524193990791274712590698823648924837098359994834590927414497598558214841950778863134511645591601152) * (23312717713865486879736063270498066254749489927217453407143219720932956119191509528493320297682207631282803933425391871689605025393887496365958754783461376000000000000000000000 : Int) = (62067551472220207830928489268074208634272047930989179819004841044546842496315613885539199261573754850494322039871179783671920643378300078329752469799909149322055483875867983043 : Int) * 48890312579068433540812244559851560642280402299843936847697217524193990791274712590698823648924837098359994834590927414497598558214841950778863134511645591601152 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082F01LogY) * q11EdgeS004G001082F01LogP6) / ((1 : Rat) - (q11EdgeS004G001082F01LogY ^ 2))))) + ((q11EdgeS004G001082F01LogK : Rat) * L2.lo)) = N3.frac (62067551472220207830928489268074208634272047930989179819004841044546842496315613885539199261573754850494322039871179783671920643378300078329752469799909149322055483875867983043) (23312717713865486879736063270498066254749489927217453407143219720932956119191509528493320297682207631282803933425391871689605025393887496365958754783461376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (27593192165231384263300772420111207910483349532807947934121922109293791251492979501905993265866536069866948326479855330777213116084161589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6984330368438347648687463508550222948897200328549133835385316789170570113039244655814117664132119585479999262084418202071085508316405992968409019215949370228736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (48890312579068433540812244559851560642280402299843936847697217524193990791274712590698823648924837098359994834590927414497598558214841950778863134511645591601152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3040728650779036088713927920964317068269369384654306787252708390774682479929741732358926476632326484013935537088115016169767530386769160 : Int) * 6984330368438347648687463508550222948897200328549133835385316789170570113039244655814117664132119585479999262084418202071085508316405992968409019215949370228736 + (596564789603939526974697571835317634185361420538299110944516753698791208183581015584971478575198742189320143465520042969822436750067288818359375 : Int) * 27593192165231384263300772420111207910483349532807947934121922109293791251492979501905993265866536069866948326479855330777213116084161589) * (48890312579068433540812244559851560642280402299843936847697217524193990791274712590698823648924837098359994834590927414497598558214841950778863134511645591601152 : Int) = (-5387639578433290116692576510362514189909127334320814506517541856506437183663343904459788408122496082346423223972787171243816334139426331061010641845458354551255 : Int) * 27593192165231384263300772420111207910483349532807947934121922109293791251492979501905993265866536069866948326479855330777213116084161589 * 6984330368438347648687463508550222948897200328549133835385316789170570113039244655814117664132119585479999262084418202071085508316405992968409019215949370228736 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082F01LogY) * q11EdgeS004G001082F01LogP6) / ((1 : Rat) - (q11EdgeS004G001082F01LogY ^ 2))))) = N3.frac (-5387639578433290116692576510362514189909127334320814506517541856506437183663343904459788408122496082346423223972787171243816334139426331061010641845458354551255) (48890312579068433540812244559851560642280402299843936847697217524193990791274712590698823648924837098359994834590927414497598558214841950778863134511645591601152) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (48890312579068433540812244559851560642280402299843936847697217524193990791274712590698823648924837098359994834590927414497598558214841950778863134511645591601152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (984784539761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (48890312579068433540812244559851560642280402299843936847697217524193990791274712590698823648924837098359994834590927414497598558214841950778863134511645591601152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5387639578433290116692576510362514189909127334320814506517541856506437183663343904459788408122496082346423223972787171243816334139426331061010641845458354551255 : Int) * 984784539761 + (1 : Int) * 48890312579068433540812244559851560642280402299843936847697217524193990791274712590698823648924837098359994834590927414497598558214841950778863134511645591601152) * (48890312579068433540812244559851560642280402299843936847697217524193990791274712590698823648924837098359994834590927414497598558214841950778863134511645591601152 : Int) = (-5387639578383644422020182735204839236134430714292201045052476052226195391131576722974214854169515765409596481296402765032233442617727676417325008426985183230423 : Int) * 48890312579068433540812244559851560642280402299843936847697217524193990791274712590698823648924837098359994834590927414497598558214841950778863134511645591601152 * 984784539761 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082F01LogY) * q11EdgeS004G001082F01LogP6) / ((1 : Rat) - (q11EdgeS004G001082F01LogY ^ 2))))) + ((q11EdgeS004G001082F01LogUp - q11EdgeS004G001082F01LogDown) / q11EdgeS004G001082F01LogDown)) = N3.frac (-5387639578383644422020182735204839236134430714292201045052476052226195391131576722974214854169515765409596481296402765032233442617727676417325008426985183230423) (48890312579068433540812244559851560642280402299843936847697217524193990791274712590698823648924837098359994834590927414497598558214841950778863134511645591601152) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G001082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (48890312579068433540812244559851560642280402299843936847697217524193990791274712590698823648924837098359994834590927414497598558214841950778863134511645591601152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (23312717713865486879736063270498066254749489927217453407143219720932956119191509528493320297682207631282803933425391871689605025393887496365958754783461376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5387639578383644422020182735204839236134430714292201045052476052226195391131576722974214854169515765409596481296402765032233442617727676417325008426985183230423 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 48890312579068433540812244559851560642280402299843936847697217524193990791274712590698823648924837098359994834590927414497598558214841950778863134511645591601152) * (23312717713865486879736063270498066254749489927217453407143219720932956119191509528493320297682207631282803933425391871689605025393887496365958754783461376000000000000000000000 : Int) = (62067551472243884725485969832490772781126425340311393134536607435188613223071284354183944176225767368852706215197753348719676546689392427294343748159024748074648263291974484797 : Int) * 48890312579068433540812244559851560642280402299843936847697217524193990791274712590698823648924837098359994834590927414497598558214841950778863134511645591601152 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082F01LogY) * q11EdgeS004G001082F01LogP6) / ((1 : Rat) - (q11EdgeS004G001082F01LogY ^ 2))))) + ((q11EdgeS004G001082F01LogUp - q11EdgeS004G001082F01LogDown) / q11EdgeS004G001082F01LogDown)) + ((q11EdgeS004G001082F01LogK : Rat) * L2.hi)) = N3.frac (62067551472243884725485969832490772781126425340311393134536607435188613223071284354183944176225767368852706215197753348719676546689392427294343748159024748074648263291974484797) (23312717713865486879736063270498066254749489927217453407143219720932956119191509528493320297682207631282803933425391871689605025393887496365958754783461376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (23312717713865486879736063270498066254749489927217453407143219720932956119191509528493320297682207631282803933425391871689605025393887496365958754783461376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2927328996511 : Int) * 23312717713865486879736063270498066254749489927217453407143219720932956119191509528493320297682207631282803933425391871689605025393887496365958754783461376000000000000000000000 ≤ (62067551472220207830928489268074208634272047930989179819004841044546842496315613885539199261573754850494322039871179783671920643378300078329752469799909149322055483875867983043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17436218410998798428110923549676845088435707819722532377579024303393409258267058768011738685150814219797618654589463888940557629942240500169278882801412798542927560490895802368 rfl
  have hInt115 : (62067551472220207830928489268074208634272047930989179819004841044546842496315613885539199261573754850494322039871179783671920643378300078329752469799909149322055483875867983043 : Int) * 1099511627776 < ((2927328996511 : Int)+1) * 23312717713865486879736063270498066254749489927217453407143219720932956119191509528493320297682207631282803933425391871689605025393887496365958754783461376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5876499302866688451625139720821221166313782107494921029564195417539546860924450760481581612531393411485185278835927982749047395451646996196679871982048577457072439509104197631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082F01LogY) * q11EdgeS004G001082F01LogP6) / ((1 : Rat) - (q11EdgeS004G001082F01LogY ^ 2))))) + ((q11EdgeS004G001082F01LogK : Rat) * L2.lo))) = N3.frac (2927328996511) 1099511627776 := root129_rdn_cert (2927328996511 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23312717713865486879736063270498066254749489927217453407143219720932956119191509528493320297682207631282803933425391871689605025393887496365958754783461376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2927328996513 : Int)-1) * 23312717713865486879736063270498066254749489927217453407143219720932956119191509528493320297682207631282803933425391871689605025393887496365958754783461376000000000000000000000 < (62067551472243884725485969832490772781126425340311393134536607435188613223071284354183944176225767368852706215197753348719676546689392427294343748159024748074648263291974484797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20156521572709482127514529124155994188594817327939446181537429656574205556911799016850895042024674538995091615433584442743369331265537658967234400234113418810294136208434921471 rfl
  have hInt119 : (62067551472243884725485969832490772781126425340311393134536607435188613223071284354183944176225767368852706215197753348719676546689392427294343748159024748074648263291974484797 : Int) * 1099511627776 ≤ (2927328996513 : Int) * 23312717713865486879736063270498066254749489927217453407143219720932956119191509528493320297682207631282803933425391871689605025393887496365958754783461376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3156196141156004752221534146342072066154672599278007225605790064358750562279710511642425255657533092287712317991807428946235694128349837398724354549347957189705863791565078528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082F01LogY) * q11EdgeS004G001082F01LogP6) / ((1 : Rat) - (q11EdgeS004G001082F01LogY ^ 2))))) + ((q11EdgeS004G001082F01LogUp - q11EdgeS004G001082F01LogDown) / q11EdgeS004G001082F01LogDown)) + ((q11EdgeS004G001082F01LogK : Rat) * L2.hi))) = N3.frac (2927328996513) 1099511627776 := root129_rup_cert (2927328996513 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G001082F01LogPositive.lo = N3.frac (2927328996511) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G001082F01LogPositive.hi = N3.frac (2927328996513) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2927328996511 : Int) * 1099511627776 = (2927328996511 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082F01LogY) * q11EdgeS004G001082F01LogP6) / ((1 : Rat) - (q11EdgeS004G001082F01LogY ^ 2))))) + ((q11EdgeS004G001082F01LogK : Rat) * L2.lo))) = q11EdgeS004G001082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2927328996513 : Int) * 1099511627776 = (2927328996513 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G001082F01LogY * q11EdgeS004G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082F01LogY) * q11EdgeS004G001082F01LogP6) / ((1 : Rat) - (q11EdgeS004G001082F01LogY ^ 2))))) + ((q11EdgeS004G001082F01LogUp - q11EdgeS004G001082F01LogDown) / q11EdgeS004G001082F01LogDown)) + ((q11EdgeS004G001082F01LogK : Rat) * L2.hi))) = q11EdgeS004G001082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G001082F01LogValue : QI := ⟨((2927328996511 : Rat) / 1099511627776), ((2927328996513 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G001082F01LogValue_exact : logI q11EdgeS004G001082F01LogArgument = q11EdgeS004G001082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G001082F01LogArgument q11EdgeS004G001082F01LogK q11EdgeS004G001082F01LogPositive q11EdgeS004G001082F01LogValue q11EdgeS004G001082F01LogK_exact q11EdgeS004G001082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F01LogArgument = N3.frac (408452707249357200390332648767846448497912441) (28502332419199200701929519139095086025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28502332419199200701929519139095086025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28502332419199200701929519139095086024999999 rfl
  have hInt7 : (0 : Int) * 28502332419199200701929519139095086025000000 < (408452707249357200390332648767846448497912441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408452707249357200390332648767846448497912440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G001082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082F01LogPositive.lo = N3.frac (2927328996511) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G001082F01LogPositive.hi = N3.frac (2927328996513) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G001082F01LogValue.lo = N3.frac (2927328996511) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G001082F01LogValue.hi = N3.frac (2927328996513) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2927328996511 : Int) * 1099511627776 = (2927328996511 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G001082F01LogPositive.lo = q11EdgeS004G001082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2927328996513 : Int) * 1099511627776 = (2927328996513 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G001082F01LogPositive.hi = q11EdgeS004G001082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G001082F01AtanMagnitude : Rat := ((19989254971521440170229 : Rat) / 2980334365950000000000)
def q11EdgeS004G001082F01AtanReduced : Rat := ((2980334365950000000000 : Rat) / 19989254971521440170229)
def q11EdgeS004G001082F01AtanRatio : Rat := ((-8067917507721440170229 : Rat) / 82937354252035760680916)
def q11EdgeS004G001082F01AtanDown : Rat := ((-53478732181 : Rat) / 549755813888)
def q11EdgeS004G001082F01AtanUp : Rat := ((-106957464361 : Rat) / 1099511627776)
def q11EdgeS004G001082F01AtanIndex : Nat := 1
theorem q11EdgeS004G001082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G001082F01AtanArgument = q11EdgeS004G001082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G001082F01AtanArgument = N3.frac (19989254971521440170229) (2980334365950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt5 : (0 : Int) * 2980334365950000000000 ≤ (19989254971521440170229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19989254971521440170229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G001082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G001082F01AtanMagnitude = N3.frac (19989254971521440170229) (2980334365950000000000) := rfl
  have hInt8 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19989254971521440170229 : Int) * 2980334365950000000000 = (19989254971521440170229 : Int) * 2980334365950000000000 := rfl
  have hBridge11 : q11EdgeS004G001082F01AtanArgument = q11EdgeS004G001082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G001082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G001082F01AtanMagnitude = q11EdgeS004G001082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G001082F01AtanMagnitude = N3.frac (19989254971521440170229) (2980334365950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt5 : (1 : Int) * 2980334365950000000000 < (19989254971521440170229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17008920605571440170228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G001082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19989254971521440170229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19989254971521440170229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2980334365950000000000 * (19989254971521440170229 : Int) = (2980334365950000000000 : Int) * 1 * (19989254971521440170229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G001082F01AtanMagnitude) = N3.frac (2980334365950000000000) (19989254971521440170229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G001082F01AtanReduced = N3.frac (2980334365950000000000) (19989254971521440170229) := rfl
  have hInt14 : (19989254971521440170229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19989254971521440170229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2980334365950000000000 : Int) * 19989254971521440170229 = (2980334365950000000000 : Int) * 19989254971521440170229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G001082F01AtanMagnitude) = q11EdgeS004G001082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G001082F01AtanIndex_exact : atIdx q11EdgeS004G001082F01AtanReduced = q11EdgeS004G001082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G001082F01AtanReduced = N3.frac (2980334365950000000000) (19989254971521440170229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (19989254971521440170229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19989254971521440170228 rfl
  have hInt12 : (1 : Int) * 19989254971521440170229 ≤ (2980334365950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3853419956078559829771 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G001082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (19989254971521440170229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19989254971521440170228 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2980334365950000000000 : Int) * 8 < (3 : Int) * 19989254971521440170229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36125089986964320510686 rfl
  have hBridge25 : q11EdgeS004G001082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G001082F01AtanIndex]
theorem q11EdgeS004G001082F01AtanRatio_exact : (q11EdgeS004G001082F01AtanReduced - (q11EdgeS004G001082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G001082F01AtanReduced * ((q11EdgeS004G001082F01AtanIndex : Rat) / 4)) = q11EdgeS004G001082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G001082F01AtanReduced = N3.frac (2980334365950000000000) (19989254971521440170229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G001082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G001082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G001082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G001082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19989254971521440170229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79957019886085760680916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2980334365950000000000 : Int) * 4 - (1 : Int) * 19989254971521440170229) * (79957019886085760680916 : Int) = (-8067917507721440170229 : Int) * 19989254971521440170229 * 4 := rfl
  have hBridge16 : (q11EdgeS004G001082F01AtanReduced - ((q11EdgeS004G001082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-8067917507721440170229) (79957019886085760680916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19989254971521440170229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19989254971521440170229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2980334365950000000000 : Int) * (1 : Int) * (19989254971521440170229 : Int) = (745083591487500000000 : Int) * 19989254971521440170229 * 4 := rfl
  have hBridge22 : (q11EdgeS004G001082F01AtanReduced * ((q11EdgeS004G001082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (745083591487500000000) (19989254971521440170229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19989254971521440170229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19989254971521440170229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 19989254971521440170229 + (745083591487500000000 : Int) * 1) * (19989254971521440170229 : Int) = (20734338563008940170229 : Int) * 1 * 19989254971521440170229 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G001082F01AtanReduced * ((q11EdgeS004G001082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (20734338563008940170229) (19989254971521440170229) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (79957019886085760680916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (19989254971521440170229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82937354252035760680916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20734338563008940170229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-8067917507721440170229 : Int) * 19989254971521440170229 * (82937354252035760680916 : Int) = (-8067917507721440170229 : Int) * 79957019886085760680916 * (20734338563008940170229 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082F01AtanReduced - ((q11EdgeS004G001082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082F01AtanReduced * ((q11EdgeS004G001082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-8067917507721440170229) (82937354252035760680916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G001082F01AtanRatio = N3.frac (-8067917507721440170229) (82937354252035760680916) := rfl
  have hInt35 : (82937354252035760680916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (82937354252035760680916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-8067917507721440170229 : Int) * 82937354252035760680916 = (-8067917507721440170229 : Int) * 82937354252035760680916 := rfl
  have hBridge38 : ((q11EdgeS004G001082F01AtanReduced - ((q11EdgeS004G001082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082F01AtanReduced * ((q11EdgeS004G001082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G001082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G001082F01AtanDown_exact : rdn q11EdgeS004G001082F01AtanRatio = q11EdgeS004G001082F01AtanDown := by
  have hBridge1 : q11EdgeS004G001082F01AtanRatio = N3.frac (-8067917507721440170229) (82937354252035760680916) := rfl
  have hInt2 : 0 < (82937354252035760680916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-106957464362 : Int) * 82937354252035760680916 ≤ (-8067917507721440170229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13394308635151598834888 rfl
  have hInt4 : (-8067917507721440170229 : Int) * 1099511627776 < ((-106957464362 : Int)+1) * 82937354252035760680916 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69543045616884161846027 rfl
  have hBridge5 : (rdn q11EdgeS004G001082F01AtanRatio) = N3.frac (-106957464362) 1099511627776 := root129_rdn_cert (-106957464362 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082F01AtanDown = N3.frac (-53478732181) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-106957464362 : Int) * 549755813888 = (-53478732181 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G001082F01AtanRatio) = q11EdgeS004G001082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G001082F01AtanUp_exact : rup q11EdgeS004G001082F01AtanRatio = q11EdgeS004G001082F01AtanUp := by
  have hBridge1 : q11EdgeS004G001082F01AtanRatio = N3.frac (-8067917507721440170229) (82937354252035760680916) := rfl
  have hInt2 : 0 < (82937354252035760680916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-106957464361 : Int)-1) * 82937354252035760680916 < (-8067917507721440170229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13394308635151598834887 rfl
  have hInt4 : (-8067917507721440170229 : Int) * 1099511627776 ≤ (-106957464361 : Int) * 82937354252035760680916 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69543045616884161846028 rfl
  have hBridge5 : (rup q11EdgeS004G001082F01AtanRatio) = N3.frac (-106957464361) 1099511627776 := root129_rup_cert (-106957464361 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082F01AtanUp = N3.frac (-106957464361) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-106957464361 : Int) * 1099511627776 = (-106957464361 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G001082F01AtanRatio) = q11EdgeS004G001082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G001082F01AtanH0 : Rat := ((1244340404475422367252426939071441098929633005655593154736123379193162275981625362626590247201928430524125255614838036891 : Rat) / (495 * 2 ^ 390))
def q11EdgeS004G001082F01AtanH1 : Rat := ((1368946269127556057518986256743876619916949149549286847357169604970696158193680932912220449940749 : Rat) / (495 * 2 ^ 312))
def q11EdgeS004G001082F01AtanH2 : Rat := ((2714752986652682837096254132194943275687324271636950331520587651722955531 : Rat) / (495 * 2 ^ 234))
def q11EdgeS004G001082F01AtanH3 : Rat := ((8976999862253775784852063563749104568767464613519 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G001082F01AtanH4 : Rat := ((3298806230779046105291135 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G001082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082F01AtanP1 : Rat := ((2859974795687125016761 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G001082F01AtanP2 : Rat := ((8179455831965612483372965866648804530931121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G001082F01AtanP3 : Rat := ((23393037521857715734819269640224192080280144645311854260061519081 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G001082F01AtanP4 : Rat := ((66903497707076269877155199879494771581684656647506295945474731979588323946423246316641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G001082F01AtanP5 : Rat := ((191342317185549491974625924966187710186096551753374142187402721441390412516642024669235819854916978638219801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G001082F01AtanP6 : Rat := ((547234204499042978175694197976917952050097756170956906413419461225605741725721109871425012088508753921733460064966054717327084561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G001082F01AtanH6_exact : hsum (-q11EdgeS004G001082F01AtanDown ^ 2) 6 0 = q11EdgeS004G001082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G001082F01AtanDown = N3.frac (-53478732181) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53478732181 : Int) * (-53478732181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2859974795687125016761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F01AtanDown ^ 2) = (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) := pow_two q11EdgeS004G001082F01AtanDown
  have hBridge8 : (q11EdgeS004G001082F01AtanDown ^ 2) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F01AtanDown ^ 2)) = N3.frac (-2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G001082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G001082F01AtanH5_exact : hsum (-q11EdgeS004G001082F01AtanDown ^ 2) 5 1 = q11EdgeS004G001082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G001082F01AtanDown = N3.frac (-53478732181) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53478732181 : Int) * (-53478732181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2859974795687125016761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F01AtanDown ^ 2) = (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) := pow_two q11EdgeS004G001082F01AtanDown
  have hBridge8 : (q11EdgeS004G001082F01AtanDown ^ 2) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F01AtanDown ^ 2)) = N3.frac (-2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2859974795687125016761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F01AtanDown ^ 2)) * q11EdgeS004G001082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082F01AtanDown ^ 2)) * q11EdgeS004G001082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082F01AtanDown ^ 2)) * q11EdgeS004G001082F01AtanH6)) = q11EdgeS004G001082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F01AtanDown ^ 2) 5 0 q11EdgeS004G001082F01AtanH6 q11EdgeS004G001082F01AtanH5 q11EdgeS004G001082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1ef5aed8b97cc31b : q11EdgeS004G001082F01AtanH4 = N3.frac (3298806230779046105291135) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G001082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F01AtanH4_exact : hsum (-q11EdgeS004G001082F01AtanDown ^ 2) 4 2 = q11EdgeS004G001082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G001082F01AtanDown = N3.frac (-53478732181) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53478732181 : Int) * (-53478732181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2859974795687125016761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F01AtanDown ^ 2) = (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) := pow_two q11EdgeS004G001082F01AtanDown
  have hBridge8 : (q11EdgeS004G001082F01AtanDown ^ 2) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F01AtanDown ^ 2)) = N3.frac (-2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F01AtanH4 = N3.frac (3298806230779046105291135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1ef5aed8b97cc31b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2859974795687125016761 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2859974795687125016761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F01AtanDown ^ 2)) * q11EdgeS004G001082F01AtanH5) = N3.frac (-2859974795687125016761) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2859974795687125016761 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3298806230779046105291135 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082F01AtanDown ^ 2)) * q11EdgeS004G001082F01AtanH5)) = N3.frac (3298806230779046105291135) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3298806230779046105291135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3298806230779046105291135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082F01AtanDown ^ 2)) * q11EdgeS004G001082F01AtanH5)) = q11EdgeS004G001082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F01AtanDown ^ 2) 4 1 q11EdgeS004G001082F01AtanH5 q11EdgeS004G001082F01AtanH4 q11EdgeS004G001082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_42c5487a85e3086a : q11EdgeS004G001082F01AtanH3 = N3.frac (8976999862253775784852063563749104568767464613519) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G001082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F01AtanH3_exact : hsum (-q11EdgeS004G001082F01AtanDown ^ 2) 3 3 = q11EdgeS004G001082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G001082F01AtanDown = N3.frac (-53478732181) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53478732181 : Int) * (-53478732181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2859974795687125016761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F01AtanDown ^ 2) = (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) := pow_two q11EdgeS004G001082F01AtanDown
  have hBridge8 : (q11EdgeS004G001082F01AtanDown ^ 2) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F01AtanDown ^ 2)) = N3.frac (-2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F01AtanH3 = N3.frac (8976999862253775784852063563749104568767464613519) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_42c5487a85e3086a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F01AtanH4 = N3.frac (3298806230779046105291135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1ef5aed8b97cc31b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2859974795687125016761 : Int) * (3298806230779046105291135 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-9434502675883717361890905526128087907659713735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F01AtanDown ^ 2)) * q11EdgeS004G001082F01AtanH4) = N3.frac (-9434502675883717361890905526128087907659713735) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-9434502675883717361890905526128087907659713735 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8976999862253775784852063563749104568767464613519 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082F01AtanDown ^ 2)) * q11EdgeS004G001082F01AtanH4)) = N3.frac (8976999862253775784852063563749104568767464613519) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8976999862253775784852063563749104568767464613519 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8976999862253775784852063563749104568767464613519 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082F01AtanDown ^ 2)) * q11EdgeS004G001082F01AtanH4)) = q11EdgeS004G001082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F01AtanDown ^ 2) 3 2 q11EdgeS004G001082F01AtanH4 q11EdgeS004G001082F01AtanH3 q11EdgeS004G001082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3d2b76ef1df9649a : q11EdgeS004G001082F01AtanH2 = N3.frac (2714752986652682837096254132194943275687324271636950331520587651722955531) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G001082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F01AtanH2_exact : hsum (-q11EdgeS004G001082F01AtanDown ^ 2) 2 4 = q11EdgeS004G001082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G001082F01AtanDown = N3.frac (-53478732181) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53478732181 : Int) * (-53478732181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2859974795687125016761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F01AtanDown ^ 2) = (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) := pow_two q11EdgeS004G001082F01AtanDown
  have hBridge8 : (q11EdgeS004G001082F01AtanDown ^ 2) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F01AtanDown ^ 2)) = N3.frac (-2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F01AtanH2 = N3.frac (2714752986652682837096254132194943275687324271636950331520587651722955531) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3d2b76ef1df9649a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F01AtanH3 = N3.frac (8976999862253775784852063563749104568767464613519) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_42c5487a85e3086a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2859974795687125016761 : Int) * (8976999862253775784852063563749104568767464613519 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-3667713335276084545581837853351760696662976268504548864754388180313137 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F01AtanDown ^ 2)) * q11EdgeS004G001082F01AtanH3) = N3.frac (-3667713335276084545581837853351760696662976268504548864754388180313137) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-3667713335276084545581837853351760696662976268504548864754388180313137 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2714752986652682837096254132194943275687324271636950331520587651722955531 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082F01AtanDown ^ 2)) * q11EdgeS004G001082F01AtanH3)) = N3.frac (2714752986652682837096254132194943275687324271636950331520587651722955531) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2714752986652682837096254132194943275687324271636950331520587651722955531 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2714752986652682837096254132194943275687324271636950331520587651722955531 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082F01AtanDown ^ 2)) * q11EdgeS004G001082F01AtanH3)) = q11EdgeS004G001082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F01AtanDown ^ 2) 2 3 q11EdgeS004G001082F01AtanH3 q11EdgeS004G001082F01AtanH2 q11EdgeS004G001082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b314527de8866468 : q11EdgeS004G001082F01AtanH1 = N3.frac (1368946269127556057518986256743876619916949149549286847357169604970696158193680932912220449940749) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G001082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F01AtanH1_exact : hsum (-q11EdgeS004G001082F01AtanDown ^ 2) 1 5 = q11EdgeS004G001082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G001082F01AtanDown = N3.frac (-53478732181) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53478732181 : Int) * (-53478732181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2859974795687125016761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F01AtanDown ^ 2) = (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) := pow_two q11EdgeS004G001082F01AtanDown
  have hBridge8 : (q11EdgeS004G001082F01AtanDown ^ 2) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F01AtanDown ^ 2)) = N3.frac (-2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F01AtanH1 = N3.frac (1368946269127556057518986256743876619916949149549286847357169604970696158193680932912220449940749) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b314527de8866468
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F01AtanH2 = N3.frac (2714752986652682837096254132194943275687324271636950331520587651722955531) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3d2b76ef1df9649a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2859974795687125016761 : Int) * (2714752986652682837096254132194943275687324271636950331520587651722955531 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-7764125118343019024680077310717516448075249625899508272759556320968899438372546594766832655091 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F01AtanDown ^ 2)) * q11EdgeS004G001082F01AtanH2) = N3.frac (-7764125118343019024680077310717516448075249625899508272759556320968899438372546594766832655091) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-7764125118343019024680077310717516448075249625899508272759556320968899438372546594766832655091 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1368946269127556057518986256743876619916949149549286847357169604970696158193680932912220449940749 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082F01AtanDown ^ 2)) * q11EdgeS004G001082F01AtanH2)) = N3.frac (1368946269127556057518986256743876619916949149549286847357169604970696158193680932912220449940749) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1368946269127556057518986256743876619916949149549286847357169604970696158193680932912220449940749 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1368946269127556057518986256743876619916949149549286847357169604970696158193680932912220449940749 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082F01AtanDown ^ 2)) * q11EdgeS004G001082F01AtanH2)) = q11EdgeS004G001082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F01AtanDown ^ 2) 1 4 q11EdgeS004G001082F01AtanH2 q11EdgeS004G001082F01AtanH1 q11EdgeS004G001082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cbd34b014c689b8a : q11EdgeS004G001082F01AtanH0 = N3.frac (1244340404475422367252426939071441098929633005655593154736123379193162275981625362626590247201928430524125255614838036891) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G001082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F01AtanH0_exact : hsum (-q11EdgeS004G001082F01AtanDown ^ 2) 0 6 = q11EdgeS004G001082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G001082F01AtanDown = N3.frac (-53478732181) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53478732181 : Int) * (-53478732181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2859974795687125016761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F01AtanDown ^ 2) = (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) := pow_two q11EdgeS004G001082F01AtanDown
  have hBridge8 : (q11EdgeS004G001082F01AtanDown ^ 2) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F01AtanDown ^ 2)) = N3.frac (-2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F01AtanH0 = N3.frac (1244340404475422367252426939071441098929633005655593154736123379193162275981625362626590247201928430524125255614838036891) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cbd34b014c689b8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F01AtanH1 = N3.frac (1368946269127556057518986256743876619916949149549286847357169604970696158193680932912220449940749) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b314527de8866468
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2859974795687125016761 : Int) * (1368946269127556057518986256743876619916949149549286847357169604970696158193680932912220449940749 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-3915151826354734192573051301108586415293134432752195704478555853342189739406269543013707752825696976628719118081893989 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F01AtanDown ^ 2)) * q11EdgeS004G001082F01AtanH1) = N3.frac (-3915151826354734192573051301108586415293134432752195704478555853342189739406269543013707752825696976628719118081893989) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-3915151826354734192573051301108586415293134432752195704478555853342189739406269543013707752825696976628719118081893989 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1244340404475422367252426939071441098929633005655593154736123379193162275981625362626590247201928430524125255614838036891 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082F01AtanDown ^ 2)) * q11EdgeS004G001082F01AtanH1)) = N3.frac (1244340404475422367252426939071441098929633005655593154736123379193162275981625362626590247201928430524125255614838036891) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1244340404475422367252426939071441098929633005655593154736123379193162275981625362626590247201928430524125255614838036891 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1244340404475422367252426939071441098929633005655593154736123379193162275981625362626590247201928430524125255614838036891 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082F01AtanDown ^ 2)) * q11EdgeS004G001082F01AtanH1)) = q11EdgeS004G001082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F01AtanDown ^ 2) 0 5 q11EdgeS004G001082F01AtanH1 q11EdgeS004G001082F01AtanH0 q11EdgeS004G001082F01AtanH1_exact hBridge33
theorem q11EdgeS004G001082F01AtanP0_exact : (q11EdgeS004G001082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G001082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G001082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bc3ae02894b82df1 : q11EdgeS004G001082F01AtanP1 = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G001082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F01AtanP1_exact : (q11EdgeS004G001082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G001082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G001082F01AtanP1 = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bc3ae02894b82df1
  have hBridge2 : q11EdgeS004G001082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082F01AtanDown = N3.frac (-53478732181) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53478732181 : Int) * (-53478732181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2859974795687125016761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F01AtanDown ^ 2) = (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) := pow_two q11EdgeS004G001082F01AtanDown
  have hBridge10 : (q11EdgeS004G001082F01AtanDown ^ 2) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2859974795687125016761 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2859974795687125016761 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F01AtanP0 * (q11EdgeS004G001082F01AtanDown ^ 2)) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2859974795687125016761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2859974795687125016761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F01AtanP0 * (q11EdgeS004G001082F01AtanDown ^ 2)) = q11EdgeS004G001082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F01AtanDown ^ 2) 0 q11EdgeS004G001082F01AtanP0 q11EdgeS004G001082F01AtanP1 q11EdgeS004G001082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_89481e909e4dfb25 : q11EdgeS004G001082F01AtanP2 = N3.frac (8179455831965612483372965866648804530931121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G001082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F01AtanP2_exact : (q11EdgeS004G001082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G001082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G001082F01AtanP2 = N3.frac (8179455831965612483372965866648804530931121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_89481e909e4dfb25
  have hBridge2 : q11EdgeS004G001082F01AtanP1 = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bc3ae02894b82df1
  have hBridge3 : q11EdgeS004G001082F01AtanDown = N3.frac (-53478732181) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53478732181 : Int) * (-53478732181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2859974795687125016761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F01AtanDown ^ 2) = (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) := pow_two q11EdgeS004G001082F01AtanDown
  have hBridge10 : (q11EdgeS004G001082F01AtanDown ^ 2) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2859974795687125016761 : Int) * (2859974795687125016761 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8179455831965612483372965866648804530931121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F01AtanP1 * (q11EdgeS004G001082F01AtanDown ^ 2)) = N3.frac (8179455831965612483372965866648804530931121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8179455831965612483372965866648804530931121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8179455831965612483372965866648804530931121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F01AtanP1 * (q11EdgeS004G001082F01AtanDown ^ 2)) = q11EdgeS004G001082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F01AtanDown ^ 2) 1 q11EdgeS004G001082F01AtanP1 q11EdgeS004G001082F01AtanP2 q11EdgeS004G001082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f32501baa90f7d9c : q11EdgeS004G001082F01AtanP3 = N3.frac (23393037521857715734819269640224192080280144645311854260061519081) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G001082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F01AtanP3_exact : (q11EdgeS004G001082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G001082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G001082F01AtanP3 = N3.frac (23393037521857715734819269640224192080280144645311854260061519081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f32501baa90f7d9c
  have hBridge2 : q11EdgeS004G001082F01AtanP2 = N3.frac (8179455831965612483372965866648804530931121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_89481e909e4dfb25
  have hBridge3 : q11EdgeS004G001082F01AtanDown = N3.frac (-53478732181) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53478732181 : Int) * (-53478732181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2859974795687125016761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F01AtanDown ^ 2) = (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) := pow_two q11EdgeS004G001082F01AtanDown
  have hBridge10 : (q11EdgeS004G001082F01AtanDown ^ 2) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8179455831965612483372965866648804530931121 : Int) * (2859974795687125016761 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (23393037521857715734819269640224192080280144645311854260061519081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F01AtanP2 * (q11EdgeS004G001082F01AtanDown ^ 2)) = N3.frac (23393037521857715734819269640224192080280144645311854260061519081) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23393037521857715734819269640224192080280144645311854260061519081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (23393037521857715734819269640224192080280144645311854260061519081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F01AtanP2 * (q11EdgeS004G001082F01AtanDown ^ 2)) = q11EdgeS004G001082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F01AtanDown ^ 2) 2 q11EdgeS004G001082F01AtanP2 q11EdgeS004G001082F01AtanP3 q11EdgeS004G001082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b1e3cb36c5d36c5b : q11EdgeS004G001082F01AtanP4 = N3.frac (66903497707076269877155199879494771581684656647506295945474731979588323946423246316641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G001082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F01AtanP4_exact : (q11EdgeS004G001082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G001082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G001082F01AtanP4 = N3.frac (66903497707076269877155199879494771581684656647506295945474731979588323946423246316641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b1e3cb36c5d36c5b
  have hBridge2 : q11EdgeS004G001082F01AtanP3 = N3.frac (23393037521857715734819269640224192080280144645311854260061519081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f32501baa90f7d9c
  have hBridge3 : q11EdgeS004G001082F01AtanDown = N3.frac (-53478732181) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53478732181 : Int) * (-53478732181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2859974795687125016761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F01AtanDown ^ 2) = (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) := pow_two q11EdgeS004G001082F01AtanDown
  have hBridge10 : (q11EdgeS004G001082F01AtanDown ^ 2) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23393037521857715734819269640224192080280144645311854260061519081 : Int) * (2859974795687125016761 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (66903497707076269877155199879494771581684656647506295945474731979588323946423246316641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F01AtanP3 * (q11EdgeS004G001082F01AtanDown ^ 2)) = N3.frac (66903497707076269877155199879494771581684656647506295945474731979588323946423246316641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66903497707076269877155199879494771581684656647506295945474731979588323946423246316641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (66903497707076269877155199879494771581684656647506295945474731979588323946423246316641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F01AtanP3 * (q11EdgeS004G001082F01AtanDown ^ 2)) = q11EdgeS004G001082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F01AtanDown ^ 2) 3 q11EdgeS004G001082F01AtanP3 q11EdgeS004G001082F01AtanP4 q11EdgeS004G001082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f8e4c78ea8e43663 : q11EdgeS004G001082F01AtanP5 = N3.frac (191342317185549491974625924966187710186096551753374142187402721441390412516642024669235819854916978638219801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G001082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F01AtanP5_exact : (q11EdgeS004G001082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G001082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G001082F01AtanP5 = N3.frac (191342317185549491974625924966187710186096551753374142187402721441390412516642024669235819854916978638219801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f8e4c78ea8e43663
  have hBridge2 : q11EdgeS004G001082F01AtanP4 = N3.frac (66903497707076269877155199879494771581684656647506295945474731979588323946423246316641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b1e3cb36c5d36c5b
  have hBridge3 : q11EdgeS004G001082F01AtanDown = N3.frac (-53478732181) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53478732181 : Int) * (-53478732181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2859974795687125016761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F01AtanDown ^ 2) = (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) := pow_two q11EdgeS004G001082F01AtanDown
  have hBridge10 : (q11EdgeS004G001082F01AtanDown ^ 2) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66903497707076269877155199879494771581684656647506295945474731979588323946423246316641 : Int) * (2859974795687125016761 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (191342317185549491974625924966187710186096551753374142187402721441390412516642024669235819854916978638219801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F01AtanP4 * (q11EdgeS004G001082F01AtanDown ^ 2)) = N3.frac (191342317185549491974625924966187710186096551753374142187402721441390412516642024669235819854916978638219801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (191342317185549491974625924966187710186096551753374142187402721441390412516642024669235819854916978638219801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (191342317185549491974625924966187710186096551753374142187402721441390412516642024669235819854916978638219801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F01AtanP4 * (q11EdgeS004G001082F01AtanDown ^ 2)) = q11EdgeS004G001082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F01AtanDown ^ 2) 4 q11EdgeS004G001082F01AtanP4 q11EdgeS004G001082F01AtanP5 q11EdgeS004G001082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_06725d7e4bcc35bc : q11EdgeS004G001082F01AtanP6 = N3.frac (547234204499042978175694197976917952050097756170956906413419461225605741725721109871425012088508753921733460064966054717327084561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G001082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F01AtanP6_exact : (q11EdgeS004G001082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G001082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G001082F01AtanP6 = N3.frac (547234204499042978175694197976917952050097756170956906413419461225605741725721109871425012088508753921733460064966054717327084561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_06725d7e4bcc35bc
  have hBridge2 : q11EdgeS004G001082F01AtanP5 = N3.frac (191342317185549491974625924966187710186096551753374142187402721441390412516642024669235819854916978638219801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f8e4c78ea8e43663
  have hBridge3 : q11EdgeS004G001082F01AtanDown = N3.frac (-53478732181) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53478732181 : Int) * (-53478732181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2859974795687125016761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F01AtanDown ^ 2) = (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanDown) := pow_two q11EdgeS004G001082F01AtanDown
  have hBridge10 : (q11EdgeS004G001082F01AtanDown ^ 2) = N3.frac (2859974795687125016761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (191342317185549491974625924966187710186096551753374142187402721441390412516642024669235819854916978638219801 : Int) * (2859974795687125016761 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (547234204499042978175694197976917952050097756170956906413419461225605741725721109871425012088508753921733460064966054717327084561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F01AtanP5 * (q11EdgeS004G001082F01AtanDown ^ 2)) = N3.frac (547234204499042978175694197976917952050097756170956906413419461225605741725721109871425012088508753921733460064966054717327084561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (547234204499042978175694197976917952050097756170956906413419461225605741725721109871425012088508753921733460064966054717327084561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (547234204499042978175694197976917952050097756170956906413419461225605741725721109871425012088508753921733460064966054717327084561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F01AtanP5 * (q11EdgeS004G001082F01AtanDown ^ 2)) = q11EdgeS004G001082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F01AtanDown ^ 2) 5 q11EdgeS004G001082F01AtanP5 q11EdgeS004G001082F01AtanP6 q11EdgeS004G001082F01AtanP5_exact hBridge19
def q11EdgeS004G001082F01AtanSeries : QI := ⟨((-261458834050220187152125233647400655927126898311021030483408329959540345531553263553527340445093728258345433952957998127478172608510889823990111250817455307 : Rat) / (6435 * 2 ^ 507)), ((-261458834047739010810904882350889991843332748065103462921172235818535929203946776708539941414375896750020556245312790227432477000791373212820752962327178037 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS004G001082F01AtanShifted : QI := ⟨((38057241345221092471567042375879774159473964238503247836908605098489380863213181501162587280512337946118733054642058929423726928520291588457504742260992111796299896509221 : Rat) / (613689422607421875 * 2 ^ 507)), ((38057241345457715887190974646724658302805404060212259038922736795378678304620354821278081627280053036208281311224243661133186261528475446351172194904740112046194161036507 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS004G001082F01AtanPositive : QI := ⟨((365845049713074945419536296347021827064965117946134116482278824425893244724549247100607485262017647708188287222499477990830911385299999989738109543003584109205984266212133 : Rat) / (613689422607421875 * 2 ^ 507)), ((365845049713311568836445889540828849448868754770961145295652458781857683884726255622975092705700895071268182344567331255942833841621223951205038289951090196876421076823259 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS004G001082F01AtanValue : QI := ⟨((1564373929935 : Rat) / 1099511627776), ((1564373929937 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5c8f9d7b39c2035d : q11EdgeS004G001082F01AtanSeries.lo = N3.frac (-261458834050220187152125233647400655927126898311021030483408329959540345531553263553527340445093728258345433952957998127478172608510889823990111250817455307) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_78c1eb4cb9db7479 : q11EdgeS004G001082F01AtanSeries.hi = N3.frac (-261458834047739010810904882350889991843332748065103462921172235818535929203946776708539941414375896750020556245312790227432477000791373212820752962327178037) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F01AtanSeries_exact : atser q11EdgeS004G001082F01AtanRatio = q11EdgeS004G001082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G001082F01AtanRatio q11EdgeS004G001082F01AtanDown q11EdgeS004G001082F01AtanUp q11EdgeS004G001082F01AtanH0 q11EdgeS004G001082F01AtanP6 q11EdgeS004G001082F01AtanSeries
    q11EdgeS004G001082F01AtanDown_exact q11EdgeS004G001082F01AtanUp_exact q11EdgeS004G001082F01AtanH0_exact q11EdgeS004G001082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F01AtanDown = N3.frac (-53478732181) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G001082F01AtanUp = N3.frac (-106957464361) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G001082F01AtanH0 = N3.frac (1244340404475422367252426939071441098929633005655593154736123379193162275981625362626590247201928430524125255614838036891) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cbd34b014c689b8a
  have hBridge7 : q11EdgeS004G001082F01AtanP6 = N3.frac (547234204499042978175694197976917952050097756170956906413419461225605741725721109871425012088508753921733460064966054717327084561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_06725d7e4bcc35bc
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-53478732181 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53478732180 rfl
  have hBridge11 : q11EdgeS004G001082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-53478732181 : Int) * (1244340404475422367252426939071441098929633005655593154736123379193162275981625362626590247201928430524125255614838036891 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (-66545747232938326575149565096871203355374169274073524646830033922043833223693751644984426539338515162729360004324089864585586889271 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanH0) = N3.frac (-66545747232938326575149565096871203355374169274073524646830033922043833223693751644984426539338515162729360004324089864585586889271) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G001082F01AtanDown) = N3.frac (53478732181) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-53478732181) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (53478732181 : Int) * (547234204499042978175694197976917952050097756170956906413419461225605741725721109871425012088508753921733460064966054717327084561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (29265391462686904700666577977363187177498177797135644448575540631297483481245695993912013566306047118654417146080778501084126815415258957541 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G001082F01AtanDown) * q11EdgeS004G001082F01AtanP6) = N3.frac (29265391462686904700666577977363187177498177797135644448575540631297483481245695993912013566306047118654417146080778501084126815415258957541) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (29265391462686904700666577977363187177498177797135644448575540631297483481245695993912013566306047118654417146080778501084126815415258957541 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (29265391462686904700666577977363187177498177797135644448575540631297483481245695993912013566306047118654417146080778501084126815415258957541 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G001082F01AtanDown) * q11EdgeS004G001082F01AtanP6) / (13 : Rat)) = N3.frac (29265391462686904700666577977363187177498177797135644448575540631297483481245695993912013566306047118654417146080778501084126815415258957541) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-66545747232938326575149565096871203355374169274073524646830033922043833223693751644984426539338515162729360004324089864585586889271 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (29265391462686904700666577977363187177498177797135644448575540631297483481245695993912013566306047118654417146080778501084126815415258957541 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-261458834050220187152125233647400655927126898311021030483408329959540345531553263553527340445093728258345433952957998127478172608510889823990111250817455307 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanH0) - (((-q11EdgeS004G001082F01AtanDown) * q11EdgeS004G001082F01AtanP6) / (13 : Rat))) = N3.frac (-261458834050220187152125233647400655927126898311021030483408329959540345531553263553527340445093728258345433952957998127478172608510889823990111250817455307) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-66545747232938326575149565096871203355374169274073524646830033922043833223693751644984426539338515162729360004324089864585586889271 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (29265391462686904700666577977363187177498177797135644448575540631297483481245695993912013566306047118654417146080778501084126815415258957541 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-261458834050191214414577173611746996014929308755715307287389165671536255746328279044880907206059755364914790966310530254503552637794816538442850144449489717 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanH0) + (((-q11EdgeS004G001082F01AtanDown) * q11EdgeS004G001082F01AtanP6) / (13 : Rat))) = N3.frac (-261458834050191214414577173611746996014929308755715307287389165671536255746328279044880907206059755364914790966310530254503552637794816538442850144449489717) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-106957464361 : Int) * 549755813888 - (-53478732181 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G001082F01AtanUp - q11EdgeS004G001082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-261458834050191214414577173611746996014929308755715307287389165671536255746328279044880907206059755364914790966310530254503552637794816538442850144449489717 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-261458834047739010810904882350889991843332748065103462921172235818535929203946776708539941414375896750020556245312790227432477000791373212820752962327178037 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanH0) + (((-q11EdgeS004G001082F01AtanDown) * q11EdgeS004G001082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G001082F01AtanUp - q11EdgeS004G001082F01AtanDown)) = N3.frac (-261458834047739010810904882350889991843332748065103462921172235818535929203946776708539941414375896750020556245312790227432477000791373212820752962327178037) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G001082F01AtanSeries.lo = N3.frac (-261458834050220187152125233647400655927126898311021030483408329959540345531553263553527340445093728258345433952957998127478172608510889823990111250817455307) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c8f9d7b39c2035d
  have hBridge53 : q11EdgeS004G001082F01AtanSeries.hi = N3.frac (-261458834047739010810904882350889991843332748065103462921172235818535929203946776708539941414375896750020556245312790227432477000791373212820752962327178037) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78c1eb4cb9db7479
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-261458834050220187152125233647400655927126898311021030483408329959540345531553263553527340445093728258345433952957998127478172608510889823990111250817455307 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-261458834050220187152125233647400655927126898311021030483408329959540345531553263553527340445093728258345433952957998127478172608510889823990111250817455307 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanH0) - (((-q11EdgeS004G001082F01AtanDown) * q11EdgeS004G001082F01AtanP6) / (13 : Rat))) = q11EdgeS004G001082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-261458834047739010810904882350889991843332748065103462921172235818535929203946776708539941414375896750020556245312790227432477000791373212820752962327178037 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-261458834047739010810904882350889991843332748065103462921172235818535929203946776708539941414375896750020556245312790227432477000791373212820752962327178037 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G001082F01AtanDown * q11EdgeS004G001082F01AtanH0) + (((-q11EdgeS004G001082F01AtanDown) * q11EdgeS004G001082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G001082F01AtanUp - q11EdgeS004G001082F01AtanDown)) = q11EdgeS004G001082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4c56536646cb39a6 : q11EdgeS004G001082F01AtanShifted.lo = N3.frac (38057241345221092471567042375879774159473964238503247836908605098489380863213181501162587280512337946118733054642058929423726928520291588457504742260992111796299896509221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73880fbea8e41b84 : q11EdgeS004G001082F01AtanShifted.hi = N3.frac (38057241345457715887190974646724658302805404060212259038922736795378678304620354821278081627280053036208281311224243661133186261528475446351172194904740112046194161036507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F01AtanShifted_exact : atanS q11EdgeS004G001082F01AtanReduced = q11EdgeS004G001082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G001082F01AtanReduced q11EdgeS004G001082F01AtanRatio q11EdgeS004G001082F01AtanIndex q11EdgeS004G001082F01AtanSeries q11EdgeS004G001082F01AtanShifted
    q11EdgeS004G001082F01AtanIndex_exact q11EdgeS004G001082F01AtanRatio_exact q11EdgeS004G001082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G001082F01AtanSeries.lo = N3.frac (-261458834050220187152125233647400655927126898311021030483408329959540345531553263553527340445093728258345433952957998127478172608510889823990111250817455307) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c8f9d7b39c2035d
  have hBridge9 : q11EdgeS004G001082F01AtanSeries.hi = N3.frac (-261458834047739010810904882350889991843332748065103462921172235818535929203946776708539941414375896750020556245312790227432477000791373212820752962327178037) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78c1eb4cb9db7479
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-261458834050220187152125233647400655927126898311021030483408329959540345531553263553527340445093728258345433952957998127478172608510889823990111250817455307 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (38057241345221092471567042375879774159473964238503247836908605098489380863213181501162587280512337946118733054642058929423726928520291588457504742260992111796299896509221 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G001082F01AtanSeries.lo) = N3.frac (38057241345221092471567042375879774159473964238503247836908605098489380863213181501162587280512337946118733054642058929423726928520291588457504742260992111796299896509221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-261458834047739010810904882350889991843332748065103462921172235818535929203946776708539941414375896750020556245312790227432477000791373212820752962327178037 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (38057241345457715887190974646724658302805404060212259038922736795378678304620354821278081627280053036208281311224243661133186261528475446351172194904740112046194161036507 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G001082F01AtanSeries.hi) = N3.frac (38057241345457715887190974646724658302805404060212259038922736795378678304620354821278081627280053036208281311224243661133186261528475446351172194904740112046194161036507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G001082F01AtanShifted.lo = N3.frac (38057241345221092471567042375879774159473964238503247836908605098489380863213181501162587280512337946118733054642058929423726928520291588457504742260992111796299896509221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c56536646cb39a6
  have hBridge21 : q11EdgeS004G001082F01AtanShifted.hi = N3.frac (38057241345457715887190974646724658302805404060212259038922736795378678304620354821278081627280053036208281311224243661133186261528475446351172194904740112046194161036507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73880fbea8e41b84
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (38057241345221092471567042375879774159473964238503247836908605098489380863213181501162587280512337946118733054642058929423726928520291588457504742260992111796299896509221 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (38057241345221092471567042375879774159473964238503247836908605098489380863213181501162587280512337946118733054642058929423726928520291588457504742260992111796299896509221 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G001082F01AtanSeries.lo) = q11EdgeS004G001082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (38057241345457715887190974646724658302805404060212259038922736795378678304620354821278081627280053036208281311224243661133186261528475446351172194904740112046194161036507 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (38057241345457715887190974646724658302805404060212259038922736795378678304620354821278081627280053036208281311224243661133186261528475446351172194904740112046194161036507 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G001082F01AtanSeries.hi) = q11EdgeS004G001082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G001082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d1ed07f380daad7d : q11EdgeS004G001082F01AtanPositive.lo = N3.frac (365845049713074945419536296347021827064965117946134116482278824425893244724549247100607485262017647708188287222499477990830911385299999989738109543003584109205984266212133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fab54fcac9187a05 : q11EdgeS004G001082F01AtanPositive.hi = N3.frac (365845049713311568836445889540828849448868754770961145295652458781857683884726255622975092705700895071268182344567331255942833841621223951205038289951090196876421076823259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F01AtanPositive_exact : atanP q11EdgeS004G001082F01AtanMagnitude = q11EdgeS004G001082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G001082F01AtanMagnitude q11EdgeS004G001082F01AtanReduced q11EdgeS004G001082F01AtanShifted q11EdgeS004G001082F01AtanPositive
    q11EdgeS004G001082F01AtanReduced_exact q11EdgeS004G001082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F01AtanMagnitude = N3.frac (19989254971521440170229) (2980334365950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt7 : (1 : Int) * 2980334365950000000000 < (19989254971521440170229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17008920605571440170228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G001082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G001082F01AtanShifted.lo = N3.frac (38057241345221092471567042375879774159473964238503247836908605098489380863213181501162587280512337946118733054642058929423726928520291588457504742260992111796299896509221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c56536646cb39a6
  have hBridge24 : q11EdgeS004G001082F01AtanShifted.hi = N3.frac (38057241345457715887190974646724658302805404060212259038922736795378678304620354821278081627280053036208281311224243661133186261528475446351172194904740112046194161036507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73880fbea8e41b84
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (38057241345457715887190974646724658302805404060212259038922736795378678304620354821278081627280053036208281311224243661133186261528475446351172194904740112046194161036507 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (365845049713074945419536296347021827064965117946134116482278824425893244724549247100607485262017647708188287222499477990830911385299999989738109543003584109205984266212133 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082F01AtanShifted.hi) = N3.frac (365845049713074945419536296347021827064965117946134116482278824425893244724549247100607485262017647708188287222499477990830911385299999989738109543003584109205984266212133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (38057241345221092471567042375879774159473964238503247836908605098489380863213181501162587280512337946118733054642058929423726928520291588457504742260992111796299896509221 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (365845049713311568836445889540828849448868754770961145295652458781857683884726255622975092705700895071268182344567331255942833841621223951205038289951090196876421076823259 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082F01AtanShifted.lo) = N3.frac (365845049713311568836445889540828849448868754770961145295652458781857683884726255622975092705700895071268182344567331255942833841621223951205038289951090196876421076823259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G001082F01AtanPositive.lo = N3.frac (365845049713074945419536296347021827064965117946134116482278824425893244724549247100607485262017647708188287222499477990830911385299999989738109543003584109205984266212133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1ed07f380daad7d
  have hBridge46 : q11EdgeS004G001082F01AtanPositive.hi = N3.frac (365845049713311568836445889540828849448868754770961145295652458781857683884726255622975092705700895071268182344567331255942833841621223951205038289951090196876421076823259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fab54fcac9187a05
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (365845049713074945419536296347021827064965117946134116482278824425893244724549247100607485262017647708188287222499477990830911385299999989738109543003584109205984266212133 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (365845049713074945419536296347021827064965117946134116482278824425893244724549247100607485262017647708188287222499477990830911385299999989738109543003584109205984266212133 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082F01AtanShifted.hi) = q11EdgeS004G001082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (365845049713311568836445889540828849448868754770961145295652458781857683884726255622975092705700895071268182344567331255942833841621223951205038289951090196876421076823259 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (365845049713311568836445889540828849448868754770961145295652458781857683884726255622975092705700895071268182344567331255942833841621223951205038289951090196876421076823259 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082F01AtanShifted.lo) = q11EdgeS004G001082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G001082F01AtanValue_exact : atanI q11EdgeS004G001082F01AtanArgument = q11EdgeS004G001082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G001082F01AtanArgument q11EdgeS004G001082F01AtanMagnitude q11EdgeS004G001082F01AtanPositive q11EdgeS004G001082F01AtanValue
    q11EdgeS004G001082F01AtanMagnitude_exact q11EdgeS004G001082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F01AtanArgument = N3.frac (19989254971521440170229) (2980334365950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt7 : (0 : Int) * 2980334365950000000000 ≤ (19989254971521440170229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19989254971521440170229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G001082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082F01AtanPositive.lo = N3.frac (365845049713074945419536296347021827064965117946134116482278824425893244724549247100607485262017647708188287222499477990830911385299999989738109543003584109205984266212133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1ed07f380daad7d
  have hBridge10 : q11EdgeS004G001082F01AtanPositive.hi = N3.frac (365845049713311568836445889540828849448868754770961145295652458781857683884726255622975092705700895071268182344567331255942833841621223951205038289951090196876421076823259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fab54fcac9187a05
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1564373929935 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (365845049713074945419536296347021827064965117946134116482278824425893244724549247100607485262017647708188287222499477990830911385299999989738109543003584109205984266212133 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 186778865581850654675759788200034756721363688030451486520844573924517699417748503166134493752808882680810125176339949109880335287046146159345276965118707423147272551006208 rfl
  have hInt13 : (365845049713074945419536296347021827064965117946134116482278824425893244724549247100607485262017647708188287222499477990830911385299999989738109543003584109205984266212133 : Int) * 1099511627776 < ((1564373929935 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 70353319010576993438679612423568765550536843784576857233122466525904919965357951431934879344324823999682499486268071604771923573705471324763232251649292576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS004G001082F01AtanPositive.lo) = N3.frac (1564373929935) 1099511627776 := root129_rdn_cert (1564373929935 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1564373929937 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (365845049713311568836445889540828849448868754770961145295652458781857683884726255622975092705700895071268182344567331255942833841621223951205038289951090196876421076823259 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 189816879285608902514050211321986940841365776449521571574375448851236116753274614426806677777310346404505063158858259169665295035452456022897177426542048891136250147241983 rfl
  have hInt17 : (365845049713311568836445889540828849448868754770961145295652458781857683884726255622975092705700895071268182344567331255942833841621223951205038289951090196876421076823259 : Int) * 1099511627776 ≤ (1564373929937 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 67315305306818745600389189301616581430534755365506772179591591599186502629831840171262695319823360275987561503749761544986963825299161461211331790225951108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS004G001082F01AtanPositive.hi) = N3.frac (1564373929937) 1099511627776 := root129_rup_cert (1564373929937 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G001082F01AtanValue.lo = N3.frac (1564373929935) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G001082F01AtanValue.hi = N3.frac (1564373929937) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1564373929935 : Int) * 1099511627776 = (1564373929935 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G001082F01AtanPositive.lo) = q11EdgeS004G001082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1564373929937 : Int) * 1099511627776 = (1564373929937 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G001082F01AtanPositive.hi) = q11EdgeS004G001082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G001082F01 : EV := ⟨⟨((2236756735771 : Rat) / 1099511627776), ((2236756735777 : Rat) / 1099511627776)⟩, ⟨((2927328996511 : Rat) / 2199023255552), ((2927328996513 : Rat) / 2199023255552)⟩, ⟨((1564373929935 : Rat) / 1099511627776), ((1564373929937 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G001082F01AtU_exact : edge q11EdgeS004G001082F01U q11EdgeS004G001082Y = q11EdgeS004G001082F01 := by
  refine q11Edge082_exact q11EdgeS004G001082F01U q11EdgeS004G001082Y q11EdgeS004G001082F01LogArgument q11EdgeS004G001082F01AtanArgument q11EdgeS004G001082F01LogValue q11EdgeS004G001082F01AtanValue q11EdgeS004G001082F01
    q11EdgeS004G001082F01LogArgument_exact q11EdgeS004G001082F01AtanArgument_exact q11EdgeS004G001082F01LogValue_exact q11EdgeS004G001082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F01U = N3.frac (19989254971521440170229) (5338757572619232605000) := rfl
  have hBridge5 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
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
  have hInt17 : 0 < (5338757572619232605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5338757572619232604999 rfl
  have hInt18 : (0 : Int) * 5338757572619232605000 ≤ (19989254971521440170229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19989254971521440170229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G001082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1067751514523846521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067751514523846520 rfl
  have hInt22 : (0 : Int) * 1067751514523846521 ≤ (596066873190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 596066873190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G001082F01LogValue.lo = N3.frac (2927328996511) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G001082F01LogValue.hi = N3.frac (2927328996513) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2927328996511 : Int) * (2199023255552 : Int) = (2927328996511 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F01LogValue.lo) = N3.frac (2927328996511) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2927328996513 : Int) * (2199023255552 : Int) = (2927328996513 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F01LogValue.hi) = N3.frac (2927328996513) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G001082F01AtanValue.lo = N3.frac (1564373929935) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G001082F01AtanValue.hi = N3.frac (1564373929937) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2927328996511 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (728305740959 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F01LogValue.lo) - (1 : Rat)) = N3.frac (728305740959) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19989254971521440170229 : Int) * (728305740959 : Int) * (11740052057944037938735045672960000 : Int) = (14558289153252296926733418937709611 : Int) * 5338757572619232605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F01LogValue.lo) - (1 : Rat))) = N3.frac (14558289153252296926733418937709611) (11740052057944037938735045672960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (596066873190000000 : Int) * (1564373929935 : Int) * (9171915670268779639636754432 : Int) = (7284933413408653046426953125 : Int) * 1067751514523846521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G001082Y * q11EdgeS004G001082F01AtanValue.lo) = N3.frac (7284933413408653046426953125) (9171915670268779639636754432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((14558289153252296926733418937709611 : Int) * 9171915670268779639636754432 + (7284933413408653046426953125 : Int) * 11740052057944037938735045672960000) * (11740052057944037938735045672960000 : Int) = (23883003922415372826159918937709611 : Int) * 11740052057944037938735045672960000 * 9171915670268779639636754432 := rfl
  have hBridge57 : ((q11EdgeS004G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F01AtanValue.lo)) = N3.frac (23883003922415372826159918937709611) (11740052057944037938735045672960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2927328996513 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (728305740961 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F01LogValue.hi) - (1 : Rat)) = N3.frac (728305740961) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19989254971521440170229 : Int) * (728305740961 : Int) * (11740052057944037938735045672960000 : Int) = (14558289153292275436676461818050069 : Int) * 5338757572619232605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F01LogValue.hi) - (1 : Rat))) = N3.frac (14558289153292275436676461818050069) (11740052057944037938735045672960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (596066873190000000 : Int) * (1564373929937 : Int) * (9171915670268779639636754432 : Int) = (7284933413417966591320546875 : Int) * 1067751514523846521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G001082Y * q11EdgeS004G001082F01AtanValue.hi) = N3.frac (7284933413417966591320546875) (9171915670268779639636754432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((14558289153292275436676461818050069 : Int) * 9171915670268779639636754432 + (7284933413417966591320546875 : Int) * 11740052057944037938735045672960000) * (11740052057944037938735045672960000 : Int) = (23883003922467272673566761818050069 : Int) * 11740052057944037938735045672960000 * 9171915670268779639636754432 := rfl
  have hBridge77 : ((q11EdgeS004G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F01AtanValue.hi)) = N3.frac (23883003922467272673566761818050069) (11740052057944037938735045672960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11740052057944037938735045672960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2236756735771 : Int) * 11740052057944037938735045672960000 ≤ (23883003922415372826159918937709611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7002140461025906198695540357595136 rfl
  have hInt80 : (23883003922415372826159918937709611 : Int) * 1099511627776 < ((2236756735771 : Int)+1) * 11740052057944037938735045672960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4737911596918131740039505315364863 rfl
  have hBridge81 : (rdn ((q11EdgeS004G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F01AtanValue.lo))) = N3.frac (2236756735771) 1099511627776 := root129_rdn_cert (2236756735771 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11740052057944037938735045672960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2236756735777 : Int)-1) * 11740052057944037938735045672960000 < (23883003922467272673566761818050069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5366365874929544389233676642156543 rfl
  have hInt84 : (23883003922467272673566761818050069 : Int) * 1099511627776 ≤ (2236756735777 : Int) * 11740052057944037938735045672960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6373686183014493549501369030803456 rfl
  have hBridge85 : (rup ((q11EdgeS004G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F01AtanValue.hi))) = N3.frac (2236756735777) 1099511627776 := root129_rup_cert (2236756735777 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G001082F01.g.lo = N3.frac (2236756735771) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2236756735771 : Int) * 1099511627776 = (2236756735771 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F01AtanValue.lo))) = q11EdgeS004G001082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G001082F01.g.hi = N3.frac (2236756735777) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2236756735777 : Int) * 1099511627776 = (2236756735777 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F01AtanValue.hi))) = q11EdgeS004G001082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G001082F01.l.lo = N3.frac (2927328996511) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2927328996511 : Int) * 2199023255552 = (2927328996511 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F01LogValue.lo) = q11EdgeS004G001082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G001082F01.l.hi = N3.frac (2927328996513) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2927328996513 : Int) * 2199023255552 = (2927328996513 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F01LogValue.hi) = q11EdgeS004G001082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G001082F01.a.lo = N3.frac (1564373929935) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1564373929935 : Int) * 1099511627776 = (1564373929935 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G001082F01AtanValue.lo = q11EdgeS004G001082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G001082F01.a.hi = N3.frac (1564373929937) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1564373929937 : Int) * 1099511627776 = (1564373929937 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G001082F01AtanValue.hi = q11EdgeS004G001082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G001082F01_exact : edge (q11EdgeS004G001082X + frequencyEdge 1) q11EdgeS004G001082Y = q11EdgeS004G001082F01 := by
  rw [q11EdgeS004G001082F01U_exact]
  exact q11EdgeS004G001082F01AtU_exact

end Li2Lean.P0.Q11Data
end
