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
def q11EdgeS004G001082P01U : Rat := ((4989542261430189517927 : Rat) / 2669378786309616302500)
def q11EdgeS004G001082P01LogArgument : Rat := ((27116130211813536810907655247228264654377329 : Rat) / 7125583104799800175482379784773771506250000)
def q11EdgeS004G001082P01AtanArgument : Rat := ((4989542261430189517927 : Rat) / 1490167182975000000000)
theorem q11EdgeS004G001082P01U_exact : q11EdgeS004G001082X - pinnedEdge 1 = q11EdgeS004G001082P01U := by
  have hBridge1 : q11EdgeS004G001082X = N3.frac (11981118612592591262729) (5338757572619232605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2669378786309616302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11981118612592591262729 : Int) * 32 - (12 : Int) * 5338757572619232605000) * (2669378786309616302500 : Int) = (4989542261430189517927 : Int) * 5338757572619232605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G001082X - pinnedEdge 1) = N3.frac (4989542261430189517927) (2669378786309616302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G001082P01U = N3.frac (4989542261430189517927) (2669378786309616302500) := rfl
  have hInt9 : (2669378786309616302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2669378786309616302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4989542261430189517927 : Int) * 2669378786309616302500 = (4989542261430189517927 : Int) * 2669378786309616302500 := rfl
  have hBridge12 : (q11EdgeS004G001082X - pinnedEdge 1) = q11EdgeS004G001082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G001082P01LogArgument_exact : q11EdgeS004G001082P01U ^ 2 + q11EdgeS004G001082Y ^ 2 = q11EdgeS004G001082P01LogArgument := by
  have hBridge1 : q11EdgeS004G001082P01U = N3.frac (4989542261430189517927) (2669378786309616302500) := rfl
  have hInt2 : (2669378786309616302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2669378786309616302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7125583104799800175482379784773771506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4989542261430189517927 : Int) * (4989542261430189517927 : Int) * (7125583104799800175482379784773771506250000 : Int) = (24895531978597889681057030247228264654377329 : Int) * 2669378786309616302500 * 2669378786309616302500 := rfl
  have hBridge6 : (q11EdgeS004G001082P01U * q11EdgeS004G001082P01U) = N3.frac (24895531978597889681057030247228264654377329) (7125583104799800175482379784773771506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P01U ^ 2) = (q11EdgeS004G001082P01U * q11EdgeS004G001082P01U) := pow_two q11EdgeS004G001082P01U
  have hBridge8 : (q11EdgeS004G001082P01U ^ 2) = N3.frac (24895531978597889681057030247228264654377329) (7125583104799800175482379784773771506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt10 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (596066873190000000 : Int) * (596066873190000000 : Int) * (1140093296767968028077180765563803441 : Int) = (355295717314503540776100000000000000 : Int) * 1067751514523846521 * 1067751514523846521 := rfl
  have hBridge14 : (q11EdgeS004G001082Y * q11EdgeS004G001082Y) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G001082Y ^ 2) = (q11EdgeS004G001082Y * q11EdgeS004G001082Y) := pow_two q11EdgeS004G001082Y
  have hBridge16 : (q11EdgeS004G001082Y ^ 2) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := hBridge15.trans hBridge14
  have hInt17 : (7125583104799800175482379784773771506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7125583104799800175482379784773771506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((24895531978597889681057030247228264654377329 : Int) * 1140093296767968028077180765563803441 + (355295717314503540776100000000000000 : Int) * 7125583104799800175482379784773771506250000) * (7125583104799800175482379784773771506250000 : Int) = (27116130211813536810907655247228264654377329 : Int) * 7125583104799800175482379784773771506250000 * 1140093296767968028077180765563803441 := rfl
  have hBridge21 : ((q11EdgeS004G001082P01U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = N3.frac (27116130211813536810907655247228264654377329) (7125583104799800175482379784773771506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G001082P01LogArgument = N3.frac (27116130211813536810907655247228264654377329) (7125583104799800175482379784773771506250000) := rfl
  have hInt23 : (7125583104799800175482379784773771506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7125583104799800175482379784773771506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27116130211813536810907655247228264654377329 : Int) * 7125583104799800175482379784773771506250000 = (27116130211813536810907655247228264654377329 : Int) * 7125583104799800175482379784773771506250000 := rfl
  have hBridge26 : ((q11EdgeS004G001082P01U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = q11EdgeS004G001082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G001082P01AtanArgument_exact : q11EdgeS004G001082P01U / q11EdgeS004G001082Y = q11EdgeS004G001082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G001082P01U = N3.frac (4989542261430189517927) (2669378786309616302500) := rfl
  have hBridge2 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt3 : (2669378786309616302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1490167182975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (596066873190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4989542261430189517927 : Int) * 1067751514523846521 * (1490167182975000000000 : Int) = (4989542261430189517927 : Int) * 2669378786309616302500 * (596066873190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G001082P01U / q11EdgeS004G001082Y) = N3.frac (4989542261430189517927) (1490167182975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G001082P01AtanArgument = N3.frac (4989542261430189517927) (1490167182975000000000) := rfl
  have hInt10 : (1490167182975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1490167182975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989542261430189517927 : Int) * 1490167182975000000000 = (4989542261430189517927 : Int) * 1490167182975000000000 := rfl
  have hBridge13 : (q11EdgeS004G001082P01U / q11EdgeS004G001082Y) = q11EdgeS004G001082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G001082P01LogK : Int := 2
def q11EdgeS004G001082P01LogDown : Rat := ((523018608261 : Rat) / 549755813888)
def q11EdgeS004G001082P01LogUp : Rat := ((1046037216523 : Rat) / 1099511627776)
def q11EdgeS004G001082P01LogY : Rat := ((-26737205627 : Rat) / 1072774422149)
theorem q11EdgeS004G001082P01LogK_exact : logRed q11EdgeS004G001082P01LogArgument = q11EdgeS004G001082P01LogK := by
  have hBridge1 : q11EdgeS004G001082P01LogArgument = N3.frac (27116130211813536810907655247228264654377329) (7125583104799800175482379784773771506250000) := rfl
  have hInt2 : (7125583104799800175482379784773771506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3421049737747186847757210186805638463596769 : Int) * 27116130211813536810907655247228264654377329 + (-13018672126265181792650663990787115878051189 : Int) * 7125583104799800175482379784773771506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G001082P01LogArgument.num = (27116130211813536810907655247228264654377329 : Int) ∧ q11EdgeS004G001082P01LogArgument.den = (7125583104799800175482379784773771506250000 : Nat) := N3.canonical hInt2 (3421049737747186847757210186805638463596769) (-13018672126265181792650663990787115878051189) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 27116130211813536810907655247228264654377329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (27116130211813536810907655247228264654377329 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 27116130211813536810907655247228264654377329 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 7125583104799800175482379784773771506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7125583104799800175482379784773771506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7125583104799800175482379784773771506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (7125583104799800175482379784773771506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27116130211813536810907655247228264654377329 : Int) * 1 * (28502332419199200701929519139095086025000000 : Int) = (27116130211813536810907655247228264654377329 : Int) * 7125583104799800175482379784773771506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G001082P01LogArgument / pow2z (2 : Int)) = N3.frac (27116130211813536810907655247228264654377329) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (28502332419199200701929519139095086025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28502332419199200701929519139095086024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (27116130211813536810907655247228264654377329 : Int) * 3 ≤ (4 : Int) * 28502332419199200701929519139095086025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32660939041356192374995110814695550136868013 rfl
  have hBridge42 : (q11EdgeS004G001082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (28502332419199200701929519139095086025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28502332419199200701929519139095086024999999 rfl
  have hInt45 : (2 : Int) * 28502332419199200701929519139095086025000000 ≤ (27116130211813536810907655247228264654377329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24343725797042209028863927463494621913131987 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G001082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G001082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G001082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 27116130211813536810907655247228264654377329 : Int) - (Nat.log2 7125583104799800175482379784773771506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G001082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G001082P01LogDown_exact : rdn (q11EdgeS004G001082P01LogArgument / pow2z q11EdgeS004G001082P01LogK) = q11EdgeS004G001082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G001082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G001082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P01LogArgument = N3.frac (27116130211813536810907655247228264654377329) (7125583104799800175482379784773771506250000) := rfl
  have hInt10 : (7125583104799800175482379784773771506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27116130211813536810907655247228264654377329 : Int) * 1 * (28502332419199200701929519139095086025000000 : Int) = (27116130211813536810907655247228264654377329 : Int) * 7125583104799800175482379784773771506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P01LogArgument / pow2z q11EdgeS004G001082P01LogK) = N3.frac (27116130211813536810907655247228264654377329) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28502332419199200701929519139095086025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1046037216522 : Int) * 28502332419199200701929519139095086025000000 ≤ (27116130211813536810907655247228264654377329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13179149459189138014427446891001747451090304 rfl
  have hInt18 : (27116130211813536810907655247228264654377329 : Int) * 1099511627776 < ((1046037216522 : Int)+1) * 28502332419199200701929519139095086025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15323182960010062687502072248093338573909695 rfl
  have hBridge19 : (rdn (q11EdgeS004G001082P01LogArgument / pow2z q11EdgeS004G001082P01LogK)) = N3.frac (1046037216522) 1099511627776 := root129_rdn_cert (1046037216522 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082P01LogDown = N3.frac (523018608261) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046037216522 : Int) * 549755813888 = (523018608261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G001082P01LogArgument / pow2z q11EdgeS004G001082P01LogK)) = q11EdgeS004G001082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082P01LogUp_exact : rup (q11EdgeS004G001082P01LogArgument / pow2z q11EdgeS004G001082P01LogK) = q11EdgeS004G001082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G001082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G001082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P01LogArgument = N3.frac (27116130211813536810907655247228264654377329) (7125583104799800175482379784773771506250000) := rfl
  have hInt10 : (7125583104799800175482379784773771506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27116130211813536810907655247228264654377329 : Int) * 1 * (28502332419199200701929519139095086025000000 : Int) = (27116130211813536810907655247228264654377329 : Int) * 7125583104799800175482379784773771506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P01LogArgument / pow2z q11EdgeS004G001082P01LogK) = N3.frac (27116130211813536810907655247228264654377329) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28502332419199200701929519139095086025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1046037216523 : Int)-1) * 28502332419199200701929519139095086025000000 < (27116130211813536810907655247228264654377329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13179149459189138014427446891001747451090303 rfl
  have hInt18 : (27116130211813536810907655247228264654377329 : Int) * 1099511627776 ≤ (1046037216523 : Int) * 28502332419199200701929519139095086025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15323182960010062687502072248093338573909696 rfl
  have hBridge19 : (rup (q11EdgeS004G001082P01LogArgument / pow2z q11EdgeS004G001082P01LogK)) = N3.frac (1046037216523) 1099511627776 := root129_rup_cert (1046037216523 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082P01LogUp = N3.frac (1046037216523) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046037216523 : Int) * 1099511627776 = (1046037216523 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G001082P01LogArgument / pow2z q11EdgeS004G001082P01LogK)) = q11EdgeS004G001082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082P01LogY_exact : logCoordinate q11EdgeS004G001082P01LogDown = q11EdgeS004G001082P01LogY := by
  have hBridge1 : q11EdgeS004G001082P01LogDown = N3.frac (523018608261) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((523018608261 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-26737205627 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G001082P01LogDown - (1 : Rat)) = N3.frac (-26737205627) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((523018608261 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1072774422149 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G001082P01LogDown + (1 : Rat)) = N3.frac (1072774422149) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-26737205627 : Int) * 549755813888 * (1072774422149 : Int) = (-26737205627 : Int) * 549755813888 * (1072774422149 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G001082P01LogDown - (1 : Rat)) / (q11EdgeS004G001082P01LogDown + (1 : Rat))) = N3.frac (-26737205627) (1072774422149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G001082P01LogDown = ((q11EdgeS004G001082P01LogDown - (1 : Rat)) / (q11EdgeS004G001082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G001082P01LogDown = N3.frac (-26737205627) (1072774422149) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G001082P01LogY = N3.frac (-26737205627) (1072774422149) := rfl
  have hInt23 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-26737205627 : Int) * 1072774422149 = (-26737205627 : Int) * 1072774422149 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G001082P01LogDown = q11EdgeS004G001082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G001082P01LogH0 : Rat := ((636040257370595543583331733705832288561343673284701189298761891076342799446851033256427955902182950611919146000568184706468 : Rat) / 635908537735543940012368095080676205390973320796085830228830021251958278980933916378883867558776086669289645837431506665315)
def q11EdgeS004G001082P01LogH1 : Rat := ((184254662610126378206754969027597601076782877071866327180637134438228609493521922071111888691473257 : Rat) / 552557954708371236972409935310605488355139234090542034307060835643566870154859101931689228524132315)
def q11EdgeS004G001082P01LogH2 : Rat := ((96069107609263311228270904905720670793914119275476532522025969969672512288 : Rat) / 480132401427943026617566266283415910226745459715915629748934641346802199315)
def q11EdgeS004G001082P01LogH3 : Rat := ((11925759039005126718576000035051093209312954655965 : Rat) / 83439979801804108453589956271785401426186284173263)
def q11EdgeS004G001082P01LogH4 : Rat := ((1151429861133726709429852 : Rat) / 10357604647354087756003809)
def q11EdgeS004G001082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082P01LogP1 : Rat := ((714878164740480463129 : Rat) / 1150844960817120861778201)
def q11EdgeS004G001082P01LogP2 : Rat := ((511050790422717524467369746587738328470641 : Rat) / 1324444123838160451644285020187069863907718796401)
def q11EdgeS004G001082P01LogP3 : Rat := ((365339051146564213756513752550129980171292610881728573959495689 : Rat) / 1524229845802993735293861162804494953100779237193382951583919496339054601)
def q11EdgeS004G001082P01LogP4 : Rat := ((261172910391684349830477381923348294514988019680282883354780448007835093077998950881 : Rat) / 1754152237169432498325110905747953931286156298700133442244637573471640857634473339465680090552801)
def q11EdgeS004G001082P01LogP5 : Rat := ((186706810860737266517928626185743161921166263891867113898034043271217920311324833942790947752939002566649 : Rat) / 2018757262652520444483708238351353032987216891416145492789936575403042155495028305964710690662781227521554431229941291001)
def q11EdgeS004G001082P01LogP6 : Rat := ((133472622292671862550212827604291688869543864786187489389865850538965661760138077484641302666957819841762439243875571209584721 : Rat) / 2323276622836618059010664998187217785806169349535875652935404333008969138582336292009441455245023193176114490018161002787870301579760214459269201)
theorem q11EdgeS004G001082P01LogH6_exact : hsum (q11EdgeS004G001082P01LogY ^ 2) 6 0 = q11EdgeS004G001082P01LogH6 := by
  have hBridge1 : q11EdgeS004G001082P01LogY = N3.frac (-26737205627) (1072774422149) := rfl
  have hInt2 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26737205627 : Int) * (-26737205627 : Int) * (1150844960817120861778201 : Int) = (714878164740480463129 : Int) * 1072774422149 * 1072774422149 := rfl
  have hBridge6 : (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) = N3.frac (714878164740480463129) (1150844960817120861778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P01LogY ^ 2) = (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) := pow_two q11EdgeS004G001082P01LogY
  have hBridge8 : (q11EdgeS004G001082P01LogY ^ 2) = N3.frac (714878164740480463129) (1150844960817120861778201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G001082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G001082P01LogH5_exact : hsum (q11EdgeS004G001082P01LogY ^ 2) 5 1 = q11EdgeS004G001082P01LogH5 := by
  have hBridge1 : q11EdgeS004G001082P01LogY = N3.frac (-26737205627) (1072774422149) := rfl
  have hInt2 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26737205627 : Int) * (-26737205627 : Int) * (1150844960817120861778201 : Int) = (714878164740480463129 : Int) * 1072774422149 * 1072774422149 := rfl
  have hBridge6 : (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) = N3.frac (714878164740480463129) (1150844960817120861778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P01LogY ^ 2) = (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) := pow_two q11EdgeS004G001082P01LogY
  have hBridge8 : (q11EdgeS004G001082P01LogY ^ 2) = N3.frac (714878164740480463129) (1150844960817120861778201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (714878164740480463129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1150844960817120861778201 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G001082P01LogY ^ 2) * q11EdgeS004G001082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082P01LogY ^ 2) * q11EdgeS004G001082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082P01LogY ^ 2) * q11EdgeS004G001082P01LogH6)) = q11EdgeS004G001082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P01LogY ^ 2) 5 0 q11EdgeS004G001082P01LogH6 q11EdgeS004G001082P01LogH5 q11EdgeS004G001082P01LogH6_exact hBridge32
theorem q11EdgeS004G001082P01LogH4_exact : hsum (q11EdgeS004G001082P01LogY ^ 2) 4 2 = q11EdgeS004G001082P01LogH4 := by
  have hBridge1 : q11EdgeS004G001082P01LogY = N3.frac (-26737205627) (1072774422149) := rfl
  have hInt2 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26737205627 : Int) * (-26737205627 : Int) * (1150844960817120861778201 : Int) = (714878164740480463129 : Int) * 1072774422149 * 1072774422149 := rfl
  have hBridge6 : (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) = N3.frac (714878164740480463129) (1150844960817120861778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P01LogY ^ 2) = (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) := pow_two q11EdgeS004G001082P01LogY
  have hBridge8 : (q11EdgeS004G001082P01LogY ^ 2) = N3.frac (714878164740480463129) (1150844960817120861778201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P01LogH4 = N3.frac (1151429861133726709429852) (10357604647354087756003809) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (714878164740480463129 : Int) * (1 : Int) * (1150844960817120861778201 : Int) = (64988924067316405739 : Int) * 1150844960817120861778201 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G001082P01LogY ^ 2) * q11EdgeS004G001082P01LogH5) = N3.frac (64988924067316405739) (1150844960817120861778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10357604647354087756003809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1150844960817120861778201 + (64988924067316405739 : Int) * 9) * (10357604647354087756003809 : Int) = (1151429861133726709429852 : Int) * 9 * 1150844960817120861778201 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082P01LogY ^ 2) * q11EdgeS004G001082P01LogH5)) = N3.frac (1151429861133726709429852) (10357604647354087756003809) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10357604647354087756003809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10357604647354087756003809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1151429861133726709429852 : Int) * 10357604647354087756003809 = (1151429861133726709429852 : Int) * 10357604647354087756003809 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082P01LogY ^ 2) * q11EdgeS004G001082P01LogH5)) = q11EdgeS004G001082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P01LogY ^ 2) 4 1 q11EdgeS004G001082P01LogH5 q11EdgeS004G001082P01LogH4 q11EdgeS004G001082P01LogH5_exact hBridge32
theorem q11EdgeS004G001082P01LogH3_exact : hsum (q11EdgeS004G001082P01LogY ^ 2) 3 3 = q11EdgeS004G001082P01LogH3 := by
  have hBridge1 : q11EdgeS004G001082P01LogY = N3.frac (-26737205627) (1072774422149) := rfl
  have hInt2 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26737205627 : Int) * (-26737205627 : Int) * (1150844960817120861778201 : Int) = (714878164740480463129 : Int) * 1072774422149 * 1072774422149 := rfl
  have hBridge6 : (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) = N3.frac (714878164740480463129) (1150844960817120861778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P01LogY ^ 2) = (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) := pow_two q11EdgeS004G001082P01LogY
  have hBridge8 : (q11EdgeS004G001082P01LogY ^ 2) = N3.frac (714878164740480463129) (1150844960817120861778201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P01LogH3 = N3.frac (11925759039005126718576000035051093209312954655965) (83439979801804108453589956271785401426186284173263) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P01LogH4 = N3.frac (1151429861133726709429852) (10357604647354087756003809) := rfl
  have hInt19 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10357604647354087756003809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11919997114543444064798565181683628775169469167609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (714878164740480463129 : Int) * (1151429861133726709429852 : Int) * (11919997114543444064798565181683628775169469167609 : Int) = (823132065954664825347836195352062020497926908 : Int) * 1150844960817120861778201 * 10357604647354087756003809 := rfl
  have hBridge23 : ((q11EdgeS004G001082P01LogY ^ 2) * q11EdgeS004G001082P01LogH4) = N3.frac (823132065954664825347836195352062020497926908) (11919997114543444064798565181683628775169469167609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11919997114543444064798565181683628775169469167609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83439979801804108453589956271785401426186284173263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11919997114543444064798565181683628775169469167609 + (823132065954664825347836195352062020497926908 : Int) * 7) * (83439979801804108453589956271785401426186284173263 : Int) = (11925759039005126718576000035051093209312954655965 : Int) * 7 * 11919997114543444064798565181683628775169469167609 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082P01LogY ^ 2) * q11EdgeS004G001082P01LogH4)) = N3.frac (11925759039005126718576000035051093209312954655965) (83439979801804108453589956271785401426186284173263) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83439979801804108453589956271785401426186284173263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83439979801804108453589956271785401426186284173263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11925759039005126718576000035051093209312954655965 : Int) * 83439979801804108453589956271785401426186284173263 = (11925759039005126718576000035051093209312954655965 : Int) * 83439979801804108453589956271785401426186284173263 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082P01LogY ^ 2) * q11EdgeS004G001082P01LogH4)) = q11EdgeS004G001082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P01LogY ^ 2) 3 2 q11EdgeS004G001082P01LogH4 q11EdgeS004G001082P01LogH3 q11EdgeS004G001082P01LogH4_exact hBridge32
theorem q11EdgeS004G001082P01LogH2_exact : hsum (q11EdgeS004G001082P01LogY ^ 2) 2 4 = q11EdgeS004G001082P01LogH2 := by
  have hBridge1 : q11EdgeS004G001082P01LogY = N3.frac (-26737205627) (1072774422149) := rfl
  have hInt2 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26737205627 : Int) * (-26737205627 : Int) * (1150844960817120861778201 : Int) = (714878164740480463129 : Int) * 1072774422149 * 1072774422149 := rfl
  have hBridge6 : (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) = N3.frac (714878164740480463129) (1150844960817120861778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P01LogY ^ 2) = (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) := pow_two q11EdgeS004G001082P01LogY
  have hBridge8 : (q11EdgeS004G001082P01LogY ^ 2) = N3.frac (714878164740480463129) (1150844960817120861778201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P01LogH2 = N3.frac (96069107609263311228270904905720670793914119275476532522025969969672512288) (480132401427943026617566266283415910226745459715915629748934641346802199315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P01LogH3 = N3.frac (11925759039005126718576000035051093209312954655965) (83439979801804108453589956271785401426186284173263) := rfl
  have hInt19 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83439979801804108453589956271785401426186284173263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (96026480285588605323513253256683182045349091943183125949786928269360439863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (714878164740480463129 : Int) * (11925759039005126718576000035051093209312954655965 : Int) * (96026480285588605323513253256683182045349091943183125949786928269360439863 : Int) = (8525464734941180951530329807497749713005466458681314447808340062414485 : Int) * 1150844960817120861778201 * 83439979801804108453589956271785401426186284173263 := rfl
  have hBridge23 : ((q11EdgeS004G001082P01LogY ^ 2) * q11EdgeS004G001082P01LogH3) = N3.frac (8525464734941180951530329807497749713005466458681314447808340062414485) (96026480285588605323513253256683182045349091943183125949786928269360439863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96026480285588605323513253256683182045349091943183125949786928269360439863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (480132401427943026617566266283415910226745459715915629748934641346802199315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 96026480285588605323513253256683182045349091943183125949786928269360439863 + (8525464734941180951530329807497749713005466458681314447808340062414485 : Int) * 5) * (480132401427943026617566266283415910226745459715915629748934641346802199315 : Int) = (96069107609263311228270904905720670793914119275476532522025969969672512288 : Int) * 5 * 96026480285588605323513253256683182045349091943183125949786928269360439863 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082P01LogY ^ 2) * q11EdgeS004G001082P01LogH3)) = N3.frac (96069107609263311228270904905720670793914119275476532522025969969672512288) (480132401427943026617566266283415910226745459715915629748934641346802199315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (480132401427943026617566266283415910226745459715915629748934641346802199315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (480132401427943026617566266283415910226745459715915629748934641346802199315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (96069107609263311228270904905720670793914119275476532522025969969672512288 : Int) * 480132401427943026617566266283415910226745459715915629748934641346802199315 = (96069107609263311228270904905720670793914119275476532522025969969672512288 : Int) * 480132401427943026617566266283415910226745459715915629748934641346802199315 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082P01LogY ^ 2) * q11EdgeS004G001082P01LogH3)) = q11EdgeS004G001082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P01LogY ^ 2) 2 3 q11EdgeS004G001082P01LogH3 q11EdgeS004G001082P01LogH2 q11EdgeS004G001082P01LogH3_exact hBridge32
theorem q11EdgeS004G001082P01LogH1_exact : hsum (q11EdgeS004G001082P01LogY ^ 2) 1 5 = q11EdgeS004G001082P01LogH1 := by
  have hBridge1 : q11EdgeS004G001082P01LogY = N3.frac (-26737205627) (1072774422149) := rfl
  have hInt2 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26737205627 : Int) * (-26737205627 : Int) * (1150844960817120861778201 : Int) = (714878164740480463129 : Int) * 1072774422149 * 1072774422149 := rfl
  have hBridge6 : (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) = N3.frac (714878164740480463129) (1150844960817120861778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P01LogY ^ 2) = (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) := pow_two q11EdgeS004G001082P01LogY
  have hBridge8 : (q11EdgeS004G001082P01LogY ^ 2) = N3.frac (714878164740480463129) (1150844960817120861778201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P01LogH1 = N3.frac (184254662610126378206754969027597601076782877071866327180637134438228609493521922071111888691473257) (552557954708371236972409935310605488355139234090542034307060835643566870154859101931689228524132315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P01LogH2 = N3.frac (96069107609263311228270904905720670793914119275476532522025969969672512288) (480132401427943026617566266283415910226745459715915629748934641346802199315) := rfl
  have hInt19 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (480132401427943026617566266283415910226745459715915629748934641346802199315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (552557954708371236972409935310605488355139234090542034307060835643566870154859101931689228524132315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (714878164740480463129 : Int) * (96069107609263311228270904905720670793914119275476532522025969969672512288 : Int) * (552557954708371236972409935310605488355139234090542034307060835643566870154859101931689228524132315 : Int) = (68677707335965882618323924062438291736465708352315744950189223706319441902221427215479183429152 : Int) * 1150844960817120861778201 * 480132401427943026617566266283415910226745459715915629748934641346802199315 := rfl
  have hBridge23 : ((q11EdgeS004G001082P01LogY ^ 2) * q11EdgeS004G001082P01LogH2) = N3.frac (68677707335965882618323924062438291736465708352315744950189223706319441902221427215479183429152) (552557954708371236972409935310605488355139234090542034307060835643566870154859101931689228524132315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (552557954708371236972409935310605488355139234090542034307060835643566870154859101931689228524132315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (552557954708371236972409935310605488355139234090542034307060835643566870154859101931689228524132315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 552557954708371236972409935310605488355139234090542034307060835643566870154859101931689228524132315 + (68677707335965882618323924062438291736465708352315744950189223706319441902221427215479183429152 : Int) * 3) * (552557954708371236972409935310605488355139234090542034307060835643566870154859101931689228524132315 : Int) = (184254662610126378206754969027597601076782877071866327180637134438228609493521922071111888691473257 : Int) * 3 * 552557954708371236972409935310605488355139234090542034307060835643566870154859101931689228524132315 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082P01LogY ^ 2) * q11EdgeS004G001082P01LogH2)) = N3.frac (184254662610126378206754969027597601076782877071866327180637134438228609493521922071111888691473257) (552557954708371236972409935310605488355139234090542034307060835643566870154859101931689228524132315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (552557954708371236972409935310605488355139234090542034307060835643566870154859101931689228524132315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (552557954708371236972409935310605488355139234090542034307060835643566870154859101931689228524132315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (184254662610126378206754969027597601076782877071866327180637134438228609493521922071111888691473257 : Int) * 552557954708371236972409935310605488355139234090542034307060835643566870154859101931689228524132315 = (184254662610126378206754969027597601076782877071866327180637134438228609493521922071111888691473257 : Int) * 552557954708371236972409935310605488355139234090542034307060835643566870154859101931689228524132315 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082P01LogY ^ 2) * q11EdgeS004G001082P01LogH2)) = q11EdgeS004G001082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P01LogY ^ 2) 1 4 q11EdgeS004G001082P01LogH2 q11EdgeS004G001082P01LogH1 q11EdgeS004G001082P01LogH2_exact hBridge32
theorem q11EdgeS004G001082P01LogH0_exact : hsum (q11EdgeS004G001082P01LogY ^ 2) 0 6 = q11EdgeS004G001082P01LogH0 := by
  have hBridge1 : q11EdgeS004G001082P01LogY = N3.frac (-26737205627) (1072774422149) := rfl
  have hInt2 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26737205627 : Int) * (-26737205627 : Int) * (1150844960817120861778201 : Int) = (714878164740480463129 : Int) * 1072774422149 * 1072774422149 := rfl
  have hBridge6 : (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) = N3.frac (714878164740480463129) (1150844960817120861778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P01LogY ^ 2) = (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) := pow_two q11EdgeS004G001082P01LogY
  have hBridge8 : (q11EdgeS004G001082P01LogY ^ 2) = N3.frac (714878164740480463129) (1150844960817120861778201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P01LogH0 = N3.frac (636040257370595543583331733705832288561343673284701189298761891076342799446851033256427955902182950611919146000568184706468) (635908537735543940012368095080676205390973320796085830228830021251958278980933916378883867558776086669289645837431506665315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P01LogH1 = N3.frac (184254662610126378206754969027597601076782877071866327180637134438228609493521922071111888691473257) (552557954708371236972409935310605488355139234090542034307060835643566870154859101931689228524132315) := rfl
  have hInt19 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (552557954708371236972409935310605488355139234090542034307060835643566870154859101931689228524132315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (635908537735543940012368095080676205390973320796085830228830021251958278980933916378883867558776086669289645837431506665315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (714878164740480463129 : Int) * (184254662610126378206754969027597601076782877071866327180637134438228609493521922071111888691473257 : Int) * (635908537735543940012368095080676205390973320796085830228830021251958278980933916378883867558776086669289645837431506665315 : Int) = (131719635051603570963638625156083170370352488615359069931869824384520465917116877544088343406863942629500163136678041153 : Int) * 1150844960817120861778201 * 552557954708371236972409935310605488355139234090542034307060835643566870154859101931689228524132315 := rfl
  have hBridge23 : ((q11EdgeS004G001082P01LogY ^ 2) * q11EdgeS004G001082P01LogH1) = N3.frac (131719635051603570963638625156083170370352488615359069931869824384520465917116877544088343406863942629500163136678041153) (635908537735543940012368095080676205390973320796085830228830021251958278980933916378883867558776086669289645837431506665315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (635908537735543940012368095080676205390973320796085830228830021251958278980933916378883867558776086669289645837431506665315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (635908537735543940012368095080676205390973320796085830228830021251958278980933916378883867558776086669289645837431506665315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 635908537735543940012368095080676205390973320796085830228830021251958278980933916378883867558776086669289645837431506665315 + (131719635051603570963638625156083170370352488615359069931869824384520465917116877544088343406863942629500163136678041153 : Int) * 1) * (635908537735543940012368095080676205390973320796085830228830021251958278980933916378883867558776086669289645837431506665315 : Int) = (636040257370595543583331733705832288561343673284701189298761891076342799446851033256427955902182950611919146000568184706468 : Int) * 1 * 635908537735543940012368095080676205390973320796085830228830021251958278980933916378883867558776086669289645837431506665315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082P01LogY ^ 2) * q11EdgeS004G001082P01LogH1)) = N3.frac (636040257370595543583331733705832288561343673284701189298761891076342799446851033256427955902182950611919146000568184706468) (635908537735543940012368095080676205390973320796085830228830021251958278980933916378883867558776086669289645837431506665315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (635908537735543940012368095080676205390973320796085830228830021251958278980933916378883867558776086669289645837431506665315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (635908537735543940012368095080676205390973320796085830228830021251958278980933916378883867558776086669289645837431506665315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (636040257370595543583331733705832288561343673284701189298761891076342799446851033256427955902182950611919146000568184706468 : Int) * 635908537735543940012368095080676205390973320796085830228830021251958278980933916378883867558776086669289645837431506665315 = (636040257370595543583331733705832288561343673284701189298761891076342799446851033256427955902182950611919146000568184706468 : Int) * 635908537735543940012368095080676205390973320796085830228830021251958278980933916378883867558776086669289645837431506665315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082P01LogY ^ 2) * q11EdgeS004G001082P01LogH1)) = q11EdgeS004G001082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P01LogY ^ 2) 0 5 q11EdgeS004G001082P01LogH1 q11EdgeS004G001082P01LogH0 q11EdgeS004G001082P01LogH1_exact hBridge32
theorem q11EdgeS004G001082P01LogP0_exact : (q11EdgeS004G001082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G001082P01LogP0 := by
  have hBridge1 : q11EdgeS004G001082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G001082P01LogP1_exact : (q11EdgeS004G001082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G001082P01LogP1 := by
  have hBridge1 : q11EdgeS004G001082P01LogP1 = N3.frac (714878164740480463129) (1150844960817120861778201) := rfl
  have hBridge2 : q11EdgeS004G001082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082P01LogY = N3.frac (-26737205627) (1072774422149) := rfl
  have hInt4 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26737205627 : Int) * (-26737205627 : Int) * (1150844960817120861778201 : Int) = (714878164740480463129 : Int) * 1072774422149 * 1072774422149 := rfl
  have hBridge8 : (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) = N3.frac (714878164740480463129) (1150844960817120861778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P01LogY ^ 2) = (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) := pow_two q11EdgeS004G001082P01LogY
  have hBridge10 : (q11EdgeS004G001082P01LogY ^ 2) = N3.frac (714878164740480463129) (1150844960817120861778201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (714878164740480463129 : Int) * (1150844960817120861778201 : Int) = (714878164740480463129 : Int) * 1 * 1150844960817120861778201 := rfl
  have hBridge15 : (q11EdgeS004G001082P01LogP0 * (q11EdgeS004G001082P01LogY ^ 2)) = N3.frac (714878164740480463129) (1150844960817120861778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (714878164740480463129 : Int) * 1150844960817120861778201 = (714878164740480463129 : Int) * 1150844960817120861778201 := rfl
  have hBridge19 : (q11EdgeS004G001082P01LogP0 * (q11EdgeS004G001082P01LogY ^ 2)) = q11EdgeS004G001082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P01LogY ^ 2) 0 q11EdgeS004G001082P01LogP0 q11EdgeS004G001082P01LogP1 q11EdgeS004G001082P01LogP0_exact hBridge19
theorem q11EdgeS004G001082P01LogP2_exact : (q11EdgeS004G001082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G001082P01LogP2 := by
  have hBridge1 : q11EdgeS004G001082P01LogP2 = N3.frac (511050790422717524467369746587738328470641) (1324444123838160451644285020187069863907718796401) := rfl
  have hBridge2 : q11EdgeS004G001082P01LogP1 = N3.frac (714878164740480463129) (1150844960817120861778201) := rfl
  have hBridge3 : q11EdgeS004G001082P01LogY = N3.frac (-26737205627) (1072774422149) := rfl
  have hInt4 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26737205627 : Int) * (-26737205627 : Int) * (1150844960817120861778201 : Int) = (714878164740480463129 : Int) * 1072774422149 * 1072774422149 := rfl
  have hBridge8 : (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) = N3.frac (714878164740480463129) (1150844960817120861778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P01LogY ^ 2) = (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) := pow_two q11EdgeS004G001082P01LogY
  have hBridge10 : (q11EdgeS004G001082P01LogY ^ 2) = N3.frac (714878164740480463129) (1150844960817120861778201) := hBridge9.trans hBridge8
  have hInt11 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1324444123838160451644285020187069863907718796401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (714878164740480463129 : Int) * (714878164740480463129 : Int) * (1324444123838160451644285020187069863907718796401 : Int) = (511050790422717524467369746587738328470641 : Int) * 1150844960817120861778201 * 1150844960817120861778201 := rfl
  have hBridge15 : (q11EdgeS004G001082P01LogP1 * (q11EdgeS004G001082P01LogY ^ 2)) = N3.frac (511050790422717524467369746587738328470641) (1324444123838160451644285020187069863907718796401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1324444123838160451644285020187069863907718796401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1324444123838160451644285020187069863907718796401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (511050790422717524467369746587738328470641 : Int) * 1324444123838160451644285020187069863907718796401 = (511050790422717524467369746587738328470641 : Int) * 1324444123838160451644285020187069863907718796401 := rfl
  have hBridge19 : (q11EdgeS004G001082P01LogP1 * (q11EdgeS004G001082P01LogY ^ 2)) = q11EdgeS004G001082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P01LogY ^ 2) 1 q11EdgeS004G001082P01LogP1 q11EdgeS004G001082P01LogP2 q11EdgeS004G001082P01LogP1_exact hBridge19
theorem q11EdgeS004G001082P01LogP3_exact : (q11EdgeS004G001082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G001082P01LogP3 := by
  have hBridge1 : q11EdgeS004G001082P01LogP3 = N3.frac (365339051146564213756513752550129980171292610881728573959495689) (1524229845802993735293861162804494953100779237193382951583919496339054601) := rfl
  have hBridge2 : q11EdgeS004G001082P01LogP2 = N3.frac (511050790422717524467369746587738328470641) (1324444123838160451644285020187069863907718796401) := rfl
  have hBridge3 : q11EdgeS004G001082P01LogY = N3.frac (-26737205627) (1072774422149) := rfl
  have hInt4 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26737205627 : Int) * (-26737205627 : Int) * (1150844960817120861778201 : Int) = (714878164740480463129 : Int) * 1072774422149 * 1072774422149 := rfl
  have hBridge8 : (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) = N3.frac (714878164740480463129) (1150844960817120861778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P01LogY ^ 2) = (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) := pow_two q11EdgeS004G001082P01LogY
  have hBridge10 : (q11EdgeS004G001082P01LogY ^ 2) = N3.frac (714878164740480463129) (1150844960817120861778201) := hBridge9.trans hBridge8
  have hInt11 : (1324444123838160451644285020187069863907718796401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1524229845802993735293861162804494953100779237193382951583919496339054601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (511050790422717524467369746587738328470641 : Int) * (714878164740480463129 : Int) * (1524229845802993735293861162804494953100779237193382951583919496339054601 : Int) = (365339051146564213756513752550129980171292610881728573959495689 : Int) * 1324444123838160451644285020187069863907718796401 * 1150844960817120861778201 := rfl
  have hBridge15 : (q11EdgeS004G001082P01LogP2 * (q11EdgeS004G001082P01LogY ^ 2)) = N3.frac (365339051146564213756513752550129980171292610881728573959495689) (1524229845802993735293861162804494953100779237193382951583919496339054601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1524229845802993735293861162804494953100779237193382951583919496339054601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1524229845802993735293861162804494953100779237193382951583919496339054601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (365339051146564213756513752550129980171292610881728573959495689 : Int) * 1524229845802993735293861162804494953100779237193382951583919496339054601 = (365339051146564213756513752550129980171292610881728573959495689 : Int) * 1524229845802993735293861162804494953100779237193382951583919496339054601 := rfl
  have hBridge19 : (q11EdgeS004G001082P01LogP2 * (q11EdgeS004G001082P01LogY ^ 2)) = q11EdgeS004G001082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P01LogY ^ 2) 2 q11EdgeS004G001082P01LogP2 q11EdgeS004G001082P01LogP3 q11EdgeS004G001082P01LogP2_exact hBridge19
theorem q11EdgeS004G001082P01LogP4_exact : (q11EdgeS004G001082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G001082P01LogP4 := by
  have hBridge1 : q11EdgeS004G001082P01LogP4 = N3.frac (261172910391684349830477381923348294514988019680282883354780448007835093077998950881) (1754152237169432498325110905747953931286156298700133442244637573471640857634473339465680090552801) := rfl
  have hBridge2 : q11EdgeS004G001082P01LogP3 = N3.frac (365339051146564213756513752550129980171292610881728573959495689) (1524229845802993735293861162804494953100779237193382951583919496339054601) := rfl
  have hBridge3 : q11EdgeS004G001082P01LogY = N3.frac (-26737205627) (1072774422149) := rfl
  have hInt4 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26737205627 : Int) * (-26737205627 : Int) * (1150844960817120861778201 : Int) = (714878164740480463129 : Int) * 1072774422149 * 1072774422149 := rfl
  have hBridge8 : (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) = N3.frac (714878164740480463129) (1150844960817120861778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P01LogY ^ 2) = (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) := pow_two q11EdgeS004G001082P01LogY
  have hBridge10 : (q11EdgeS004G001082P01LogY ^ 2) = N3.frac (714878164740480463129) (1150844960817120861778201) := hBridge9.trans hBridge8
  have hInt11 : (1524229845802993735293861162804494953100779237193382951583919496339054601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1754152237169432498325110905747953931286156298700133442244637573471640857634473339465680090552801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (365339051146564213756513752550129980171292610881728573959495689 : Int) * (714878164740480463129 : Int) * (1754152237169432498325110905747953931286156298700133442244637573471640857634473339465680090552801 : Int) = (261172910391684349830477381923348294514988019680282883354780448007835093077998950881 : Int) * 1524229845802993735293861162804494953100779237193382951583919496339054601 * 1150844960817120861778201 := rfl
  have hBridge15 : (q11EdgeS004G001082P01LogP3 * (q11EdgeS004G001082P01LogY ^ 2)) = N3.frac (261172910391684349830477381923348294514988019680282883354780448007835093077998950881) (1754152237169432498325110905747953931286156298700133442244637573471640857634473339465680090552801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1754152237169432498325110905747953931286156298700133442244637573471640857634473339465680090552801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1754152237169432498325110905747953931286156298700133442244637573471640857634473339465680090552801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (261172910391684349830477381923348294514988019680282883354780448007835093077998950881 : Int) * 1754152237169432498325110905747953931286156298700133442244637573471640857634473339465680090552801 = (261172910391684349830477381923348294514988019680282883354780448007835093077998950881 : Int) * 1754152237169432498325110905747953931286156298700133442244637573471640857634473339465680090552801 := rfl
  have hBridge19 : (q11EdgeS004G001082P01LogP3 * (q11EdgeS004G001082P01LogY ^ 2)) = q11EdgeS004G001082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P01LogY ^ 2) 3 q11EdgeS004G001082P01LogP3 q11EdgeS004G001082P01LogP4 q11EdgeS004G001082P01LogP3_exact hBridge19
theorem q11EdgeS004G001082P01LogP5_exact : (q11EdgeS004G001082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G001082P01LogP5 := by
  have hBridge1 : q11EdgeS004G001082P01LogP5 = N3.frac (186706810860737266517928626185743161921166263891867113898034043271217920311324833942790947752939002566649) (2018757262652520444483708238351353032987216891416145492789936575403042155495028305964710690662781227521554431229941291001) := rfl
  have hBridge2 : q11EdgeS004G001082P01LogP4 = N3.frac (261172910391684349830477381923348294514988019680282883354780448007835093077998950881) (1754152237169432498325110905747953931286156298700133442244637573471640857634473339465680090552801) := rfl
  have hBridge3 : q11EdgeS004G001082P01LogY = N3.frac (-26737205627) (1072774422149) := rfl
  have hInt4 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26737205627 : Int) * (-26737205627 : Int) * (1150844960817120861778201 : Int) = (714878164740480463129 : Int) * 1072774422149 * 1072774422149 := rfl
  have hBridge8 : (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) = N3.frac (714878164740480463129) (1150844960817120861778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P01LogY ^ 2) = (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) := pow_two q11EdgeS004G001082P01LogY
  have hBridge10 : (q11EdgeS004G001082P01LogY ^ 2) = N3.frac (714878164740480463129) (1150844960817120861778201) := hBridge9.trans hBridge8
  have hInt11 : (1754152237169432498325110905747953931286156298700133442244637573471640857634473339465680090552801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2018757262652520444483708238351353032987216891416145492789936575403042155495028305964710690662781227521554431229941291001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (261172910391684349830477381923348294514988019680282883354780448007835093077998950881 : Int) * (714878164740480463129 : Int) * (2018757262652520444483708238351353032987216891416145492789936575403042155495028305964710690662781227521554431229941291001 : Int) = (186706810860737266517928626185743161921166263891867113898034043271217920311324833942790947752939002566649 : Int) * 1754152237169432498325110905747953931286156298700133442244637573471640857634473339465680090552801 * 1150844960817120861778201 := rfl
  have hBridge15 : (q11EdgeS004G001082P01LogP4 * (q11EdgeS004G001082P01LogY ^ 2)) = N3.frac (186706810860737266517928626185743161921166263891867113898034043271217920311324833942790947752939002566649) (2018757262652520444483708238351353032987216891416145492789936575403042155495028305964710690662781227521554431229941291001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2018757262652520444483708238351353032987216891416145492789936575403042155495028305964710690662781227521554431229941291001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2018757262652520444483708238351353032987216891416145492789936575403042155495028305964710690662781227521554431229941291001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (186706810860737266517928626185743161921166263891867113898034043271217920311324833942790947752939002566649 : Int) * 2018757262652520444483708238351353032987216891416145492789936575403042155495028305964710690662781227521554431229941291001 = (186706810860737266517928626185743161921166263891867113898034043271217920311324833942790947752939002566649 : Int) * 2018757262652520444483708238351353032987216891416145492789936575403042155495028305964710690662781227521554431229941291001 := rfl
  have hBridge19 : (q11EdgeS004G001082P01LogP4 * (q11EdgeS004G001082P01LogY ^ 2)) = q11EdgeS004G001082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P01LogY ^ 2) 4 q11EdgeS004G001082P01LogP4 q11EdgeS004G001082P01LogP5 q11EdgeS004G001082P01LogP4_exact hBridge19
theorem q11EdgeS004G001082P01LogP6_exact : (q11EdgeS004G001082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G001082P01LogP6 := by
  have hBridge1 : q11EdgeS004G001082P01LogP6 = N3.frac (133472622292671862550212827604291688869543864786187489389865850538965661760138077484641302666957819841762439243875571209584721) (2323276622836618059010664998187217785806169349535875652935404333008969138582336292009441455245023193176114490018161002787870301579760214459269201) := rfl
  have hBridge2 : q11EdgeS004G001082P01LogP5 = N3.frac (186706810860737266517928626185743161921166263891867113898034043271217920311324833942790947752939002566649) (2018757262652520444483708238351353032987216891416145492789936575403042155495028305964710690662781227521554431229941291001) := rfl
  have hBridge3 : q11EdgeS004G001082P01LogY = N3.frac (-26737205627) (1072774422149) := rfl
  have hInt4 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26737205627 : Int) * (-26737205627 : Int) * (1150844960817120861778201 : Int) = (714878164740480463129 : Int) * 1072774422149 * 1072774422149 := rfl
  have hBridge8 : (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) = N3.frac (714878164740480463129) (1150844960817120861778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P01LogY ^ 2) = (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) := pow_two q11EdgeS004G001082P01LogY
  have hBridge10 : (q11EdgeS004G001082P01LogY ^ 2) = N3.frac (714878164740480463129) (1150844960817120861778201) := hBridge9.trans hBridge8
  have hInt11 : (2018757262652520444483708238351353032987216891416145492789936575403042155495028305964710690662781227521554431229941291001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2323276622836618059010664998187217785806169349535875652935404333008969138582336292009441455245023193176114490018161002787870301579760214459269201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186706810860737266517928626185743161921166263891867113898034043271217920311324833942790947752939002566649 : Int) * (714878164740480463129 : Int) * (2323276622836618059010664998187217785806169349535875652935404333008969138582336292009441455245023193176114490018161002787870301579760214459269201 : Int) = (133472622292671862550212827604291688869543864786187489389865850538965661760138077484641302666957819841762439243875571209584721 : Int) * 2018757262652520444483708238351353032987216891416145492789936575403042155495028305964710690662781227521554431229941291001 * 1150844960817120861778201 := rfl
  have hBridge15 : (q11EdgeS004G001082P01LogP5 * (q11EdgeS004G001082P01LogY ^ 2)) = N3.frac (133472622292671862550212827604291688869543864786187489389865850538965661760138077484641302666957819841762439243875571209584721) (2323276622836618059010664998187217785806169349535875652935404333008969138582336292009441455245023193176114490018161002787870301579760214459269201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2323276622836618059010664998187217785806169349535875652935404333008969138582336292009441455245023193176114490018161002787870301579760214459269201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2323276622836618059010664998187217785806169349535875652935404333008969138582336292009441455245023193176114490018161002787870301579760214459269201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133472622292671862550212827604291688869543864786187489389865850538965661760138077484641302666957819841762439243875571209584721 : Int) * 2323276622836618059010664998187217785806169349535875652935404333008969138582336292009441455245023193176114490018161002787870301579760214459269201 = (133472622292671862550212827604291688869543864786187489389865850538965661760138077484641302666957819841762439243875571209584721 : Int) * 2323276622836618059010664998187217785806169349535875652935404333008969138582336292009441455245023193176114490018161002787870301579760214459269201 := rfl
  have hBridge19 : (q11EdgeS004G001082P01LogP5 * (q11EdgeS004G001082P01LogY ^ 2)) = q11EdgeS004G001082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P01LogY ^ 2) 5 q11EdgeS004G001082P01LogP5 q11EdgeS004G001082P01LogP6 q11EdgeS004G001082P01LogP5_exact hBridge19
def q11EdgeS004G001082P01LogPositive : QI := ⟨((367357060163 : Rat) / 274877906944), ((734714120327 : Rat) / 549755813888)⟩
theorem q11EdgeS004G001082P01LogPositive_exact : logPos q11EdgeS004G001082P01LogArgument q11EdgeS004G001082P01LogK = q11EdgeS004G001082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G001082P01LogArgument q11EdgeS004G001082P01LogK q11EdgeS004G001082P01LogDown q11EdgeS004G001082P01LogUp q11EdgeS004G001082P01LogY q11EdgeS004G001082P01LogH0 q11EdgeS004G001082P01LogP6 q11EdgeS004G001082P01LogPositive
    q11EdgeS004G001082P01LogDown_exact q11EdgeS004G001082P01LogUp_exact q11EdgeS004G001082P01LogY_exact q11EdgeS004G001082P01LogH0_exact q11EdgeS004G001082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P01LogDown = N3.frac (523018608261) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G001082P01LogUp = N3.frac (1046037216523) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G001082P01LogY = N3.frac (-26737205627) (1072774422149) := rfl
  have hBridge7 : q11EdgeS004G001082P01LogH0 = N3.frac (636040257370595543583331733705832288561343673284701189298761891076342799446851033256427955902182950611919146000568184706468) (635908537735543940012368095080676205390973320796085830228830021251958278980933916378883867558776086669289645837431506665315) := rfl
  have hBridge8 : q11EdgeS004G001082P01LogP6 = N3.frac (133472622292671862550212827604291688869543864786187489389865850538965661760138077484641302666957819841762439243875571209584721) (2323276622836618059010664998187217785806169349535875652935404333008969138582336292009441455245023193176114490018161002787870301579760214459269201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (523018608261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523018608260 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G001082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1072774422149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1072774422148 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-26737205627 : Int) * 1 < (0 : Int) * 1072774422149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26737205626 rfl
  have hBridge16 : q11EdgeS004G001082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G001082P01LogY) = N3.frac (26737205627) (1072774422149) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-26737205627) (1072774422149))
  have hInt18 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (635908537735543940012368095080676205390973320796085830228830021251958278980933916378883867558776086669289645837431506665315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (682186414108863711224966903113256305774475442837696581184740042488912932268427914731712627565944263670326741877559447757249741066061935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-26737205627 : Int) * (636040257370595543583331733705832288561343673284701189298761891076342799446851033256427955902182950611919146000568184706468 : Int) * (682186414108863711224966903113256305774475442837696581184740042488912932268427914731712627565944263670326741877559447757249741066061935 : Int) = (-17005939148367615392237380973847244628440645796028562211532448618219553783951277933814529676467953848684467683715426213330951552895436 : Int) * 1072774422149 * 635908537735543940012368095080676205390973320796085830228830021251958278980933916378883867558776086669289645837431506665315 := rfl
  have hBridge22 : (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogH0) = N3.frac (-17005939148367615392237380973847244628440645796028562211532448618219553783951277933814529676467953848684467683715426213330951552895436) (682186414108863711224966903113256305774475442837696581184740042488912932268427914731712627565944263670326741877559447757249741066061935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (682186414108863711224966903113256305774475442837696581184740042488912932268427914731712627565944263670326741877559447757249741066061935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (682186414108863711224966903113256305774475442837696581184740042488912932268427914731712627565944263670326741877559447757249741066061935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-17005939148367615392237380973847244628440645796028562211532448618219553783951277933814529676467953848684467683715426213330951552895436 : Int) * (682186414108863711224966903113256305774475442837696581184740042488912932268427914731712627565944263670326741877559447757249741066061935 : Int) = (-34011878296735230784474761947694489256881291592057124423064897236439107567902555867629059352935907697368935367430852426661903105790872 : Int) * 1 * 682186414108863711224966903113256305774475442837696581184740042488912932268427914731712627565944263670326741877559447757249741066061935 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogH0)) = N3.frac (-34011878296735230784474761947694489256881291592057124423064897236439107567902555867629059352935907697368935367430852426661903105790872) (682186414108863711224966903113256305774475442837696581184740042488912932268427914731712627565944263670326741877559447757249741066061935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2323276622836618059010664998187217785806169349535875652935404333008969138582336292009441455245023193176114490018161002787870301579760214459269201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2492351736555833155492584126058512692686228578067584204922496458967367634076840116718819883202725401267609022018298498281403940803585625900522831599607932949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26737205627 : Int) * (133472622292671862550212827604291688869543864786187489389865850538965661760138077484641302666957819841762439243875571209584721 : Int) * (2492351736555833155492584126058512692686228578067584204922496458967367634076840116718819883202725401267609022018298498281403940803585625900522831599607932949 : Int) = (3568684947814071764242120984269048672992101490484579293191724015805573674372942529619313443743594727644822940148595547832747798654425067 : Int) * 1072774422149 * 2323276622836618059010664998187217785806169349535875652935404333008969138582336292009441455245023193176114490018161002787870301579760214459269201 := rfl
  have hBridge32 : ((-q11EdgeS004G001082P01LogY) * q11EdgeS004G001082P01LogP6) = N3.frac (3568684947814071764242120984269048672992101490484579293191724015805573674372942529619313443743594727644822940148595547832747798654425067) (2492351736555833155492584126058512692686228578067584204922496458967367634076840116718819883202725401267609022018298498281403940803585625900522831599607932949) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1072774422149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-26737205627 : Int) * (-26737205627 : Int) * (1150844960817120861778201 : Int) = (714878164740480463129 : Int) * 1072774422149 * 1072774422149 := rfl
  have hBridge37 : (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) = N3.frac (714878164740480463129) (1150844960817120861778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G001082P01LogY ^ 2) = (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogY) := pow_two q11EdgeS004G001082P01LogY
  have hBridge39 : (q11EdgeS004G001082P01LogY ^ 2) = N3.frac (714878164740480463129) (1150844960817120861778201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1150844960817120861778201 - (714878164740480463129 : Int) * 1) * (1150844960817120861778201 : Int) = (1150130082652380381315072 : Int) * 1 * 1150844960817120861778201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G001082P01LogY ^ 2)) = N3.frac (1150130082652380381315072) (1150844960817120861778201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2492351736555833155492584126058512692686228578067584204922496458967367634076840116718819883202725401267609022018298498281403940803585625900522831599607932949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1150844960817120861778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2490803545534471143118405161895432769637788957420352259859366557898139023532251000881411508007121438371157139533014891786122018671933881368983148387503177728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1150130082652380381315072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3568684947814071764242120984269048672992101490484579293191724015805573674372942529619313443743594727644822940148595547832747798654425067 : Int) * 1150844960817120861778201 * (2490803545534471143118405161895432769637788957420352259859366557898139023532251000881411508007121438371157139533014891786122018671933881368983148387503177728 : Int) = (3568684947814071764242120984269048672992101490484579293191724015805573674372942529619313443743594727644822940148595547832747798654425067 : Int) * 2492351736555833155492584126058512692686228578067584204922496458967367634076840116718819883202725401267609022018298498281403940803585625900522831599607932949 * (1150130082652380381315072 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G001082P01LogY) * q11EdgeS004G001082P01LogP6) / ((1 : Rat) - (q11EdgeS004G001082P01LogY ^ 2))) = N3.frac (3568684947814071764242120984269048672992101490484579293191724015805573674372942529619313443743594727644822940148595547832747798654425067) (2490803545534471143118405161895432769637788957420352259859366557898139023532251000881411508007121438371157139533014891786122018671933881368983148387503177728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2490803545534471143118405161895432769637788957420352259859366557898139023532251000881411508007121438371157139533014891786122018671933881368983148387503177728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1245401772767235571559202580947716384818894478710176129929683278949069511766125500440705754003560719185578569766507445893061009335966940684491574193751588864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3568684947814071764242120984269048672992101490484579293191724015805573674372942529619313443743594727644822940148595547832747798654425067 : Int) * (1245401772767235571559202580947716384818894478710176129929683278949069511766125500440705754003560719185578569766507445893061009335966940684491574193751588864 : Int) = (3568684947814071764242120984269048672992101490484579293191724015805573674372942529619313443743594727644822940148595547832747798654425067 : Int) * 1 * 2490803545534471143118405161895432769637788957420352259859366557898139023532251000881411508007121438371157139533014891786122018671933881368983148387503177728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G001082P01LogY) * q11EdgeS004G001082P01LogP6) / ((1 : Rat) - (q11EdgeS004G001082P01LogY ^ 2)))) = N3.frac (3568684947814071764242120984269048672992101490484579293191724015805573674372942529619313443743594727644822940148595547832747798654425067) (1245401772767235571559202580947716384818894478710176129929683278949069511766125500440705754003560719185578569766507445893061009335966940684491574193751588864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G001082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G001082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G001082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G001082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1046037216523 : Int) * 549755813888 - (523018608261 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G001082P01LogUp - q11EdgeS004G001082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1046037216522 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (523018608261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1046037216522 : Int) = (1 : Int) * 1099511627776 * (523018608261 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G001082P01LogUp - q11EdgeS004G001082P01LogDown) / q11EdgeS004G001082P01LogDown) = N3.frac (1) (1046037216522) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (682186414108863711224966903113256305774475442837696581184740042488912932268427914731712627565944263670326741877559447757249741066061935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1245401772767235571559202580947716384818894478710176129929683278949069511766125500440705754003560719185578569766507445893061009335966940684491574193751588864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (130767186140559735013716270999510220405983920264568493642616744289652298735443177546274104170373875514485749825483281818771405980276528771871615290343916830720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-34011878296735230784474761947694489256881291592057124423064897236439107567902555867629059352935907697368935367430852426661903105790872 : Int) * 1245401772767235571559202580947716384818894478710176129929683278949069511766125500440705754003560719185578569766507445893061009335966940684491574193751588864 - (3568684947814071764242120984269048672992101490484579293191724015805573674372942529619313443743594727644822940148595547832747798654425067 : Int) * 682186414108863711224966903113256305774475442837696581184740042488912932268427914731712627565944263670326741877559447757249741066061935) * (130767186140559735013716270999510220405983920264568493642616744289652298735443177546274104170373875514485749825483281818771405980276528771871615290343916830720 : Int) = (-6519680732764465574858517539493790761580800058752782287518547099708112380474544776421816310243636940674182701432168695302855293163427654243381105030376902499 : Int) * 682186414108863711224966903113256305774475442837696581184740042488912932268427914731712627565944263670326741877559447757249741066061935 * 1245401772767235571559202580947716384818894478710176129929683278949069511766125500440705754003560719185578569766507445893061009335966940684491574193751588864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082P01LogY) * q11EdgeS004G001082P01LogP6) / ((1 : Rat) - (q11EdgeS004G001082P01LogY ^ 2))))) = N3.frac (-6519680732764465574858517539493790761580800058752782287518547099708112380474544776421816310243636940674182701432168695302855293163427654243381105030376902499) (130767186140559735013716270999510220405983920264568493642616744289652298735443177546274104170373875514485749825483281818771405980276528771871615290343916830720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G001082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (130767186140559735013716270999510220405983920264568493642616744289652298735443177546274104170373875514485749825483281818771405980276528771871615290343916830720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12470930685096715451594950771285078087423698450524186481725382260289411424202268366458330552136790801476073248432472402455463979747441174685632256540672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6519680732764465574858517539493790761580800058752782287518547099708112380474544776421816310243636940674182701432168695302855293163427654243381105030376902499 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 130767186140559735013716270999510220405983920264568493642616744289652298735443177546274104170373875514485749825483281818771405980276528771871615290343916830720) * (12470930685096715451594950771285078087423698450524186481725382260289411424202268366458330552136790801476073248432472402455463979747441174685632256540672000000000000000000000 : Int) = (16666615680065975888050382741833931232197567681891755625217230272293885833276225369451781183885420414614533443553029600876375858851368551580056764682757064832652696937794573 : Int) * 130767186140559735013716270999510220405983920264568493642616744289652298735443177546274104170373875514485749825483281818771405980276528771871615290343916830720 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082P01LogY) * q11EdgeS004G001082P01LogP6) / ((1 : Rat) - (q11EdgeS004G001082P01LogY ^ 2))))) + ((q11EdgeS004G001082P01LogK : Rat) * L2.lo)) = N3.frac (16666615680065975888050382741833931232197567681891755625217230272293885833276225369451781183885420414614533443553029600876375858851368551580056764682757064832652696937794573) (12470930685096715451594950771285078087423698450524186481725382260289411424202268366458330552136790801476073248432472402455463979747441174685632256540672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (682186414108863711224966903113256305774475442837696581184740042488912932268427914731712627565944263670326741877559447757249741066061935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1245401772767235571559202580947716384818894478710176129929683278949069511766125500440705754003560719185578569766507445893061009335966940684491574193751588864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (130767186140559735013716270999510220405983920264568493642616744289652298735443177546274104170373875514485749825483281818771405980276528771871615290343916830720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-34011878296735230784474761947694489256881291592057124423064897236439107567902555867629059352935907697368935367430852426661903105790872 : Int) * 1245401772767235571559202580947716384818894478710176129929683278949069511766125500440705754003560719185578569766507445893061009335966940684491574193751588864 + (3568684947814071764242120984269048672992101490484579293191724015805573674372942529619313443743594727644822940148595547832747798654425067 : Int) * 682186414108863711224966903113256305774475442837696581184740042488912932268427914731712627565944263670326741877559447757249741066061935) * (130767186140559735013716270999510220405983920264568493642616744289652298735443177546274104170373875514485749825483281818771405980276528771871615290343916830720 : Int) = (-6519680732764465574109093700452835691089954652056282066190205786706350728904282733102645838625319009454126878246013802497442475732222589198504067312947638429 : Int) * 682186414108863711224966903113256305774475442837696581184740042488912932268427914731712627565944263670326741877559447757249741066061935 * 1245401772767235571559202580947716384818894478710176129929683278949069511766125500440705754003560719185578569766507445893061009335966940684491574193751588864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P01LogY) * q11EdgeS004G001082P01LogP6) / ((1 : Rat) - (q11EdgeS004G001082P01LogY ^ 2))))) = N3.frac (-6519680732764465574109093700452835691089954652056282066190205786706350728904282733102645838625319009454126878246013802497442475732222589198504067312947638429) (130767186140559735013716270999510220405983920264568493642616744289652298735443177546274104170373875514485749825483281818771405980276528771871615290343916830720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (130767186140559735013716270999510220405983920264568493642616744289652298735443177546274104170373875514485749825483281818771405980276528771871615290343916830720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1046037216522 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (130767186140559735013716270999510220405983920264568493642616744289652298735443177546274104170373875514485749825483281818771405980276528771871615290343916830720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6519680732764465574109093700452835691089954652056282066190205786706350728904282733102645838625319009454126878246013802497442475732222589198504067312947638429 : Int) * 1046037216522 + (1 : Int) * 130767186140559735013716270999510220405983920264568493642616744289652298735443177546274104170373875514485749825483281818771405980276528771871615290343916830720) * (130767186140559735013716270999510220405983920264568493642616744289652298735443177546274104170373875514485749825483281818771405980276528771871615290343916830720 : Int) = (-6519680732639453591671842175186385730660990964915283752439036751947546785789550723004113103175455229210245973890905353132179479917259039981087355362633920669 : Int) * 130767186140559735013716270999510220405983920264568493642616744289652298735443177546274104170373875514485749825483281818771405980276528771871615290343916830720 * 1046037216522 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P01LogY) * q11EdgeS004G001082P01LogP6) / ((1 : Rat) - (q11EdgeS004G001082P01LogY ^ 2))))) + ((q11EdgeS004G001082P01LogUp - q11EdgeS004G001082P01LogDown) / q11EdgeS004G001082P01LogDown)) = N3.frac (-6519680732639453591671842175186385730660990964915283752439036751947546785789550723004113103175455229210245973890905353132179479917259039981087355362633920669) (130767186140559735013716270999510220405983920264568493642616744289652298735443177546274104170373875514485749825483281818771405980276528771871615290343916830720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G001082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (130767186140559735013716270999510220405983920264568493642616744289652298735443177546274104170373875514485749825483281818771405980276528771871615290343916830720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12470930685096715451594950771285078087423698450524186481725382260289411424202268366458330552136790801476073248432472402455463979747441174685632256540672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6519680732639453591671842175186385730660990964915283752439036751947546785789550723004113103175455229210245973890905353132179479917259039981087355362633920669 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 130767186140559735013716270999510220405983920264568493642616744289652298735443177546274104170373875514485749825483281818771405980276528771871615290343916830720) * (12470930685096715451594950771285078087423698450524186481725382260289411424202268366458330552136790801476073248432472402455463979747441174685632256540672000000000000000000000 : Int) = (16666615680077897959836138827858074880435486691657048648888521450834087266645883605192157446983094600039002908416044879997741149769445560580819376227203632308328587915719667 : Int) * 130767186140559735013716270999510220405983920264568493642616744289652298735443177546274104170373875514485749825483281818771405980276528771871615290343916830720 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P01LogY) * q11EdgeS004G001082P01LogP6) / ((1 : Rat) - (q11EdgeS004G001082P01LogY ^ 2))))) + ((q11EdgeS004G001082P01LogUp - q11EdgeS004G001082P01LogDown) / q11EdgeS004G001082P01LogDown)) + ((q11EdgeS004G001082P01LogK : Rat) * L2.hi)) = N3.frac (16666615680077897959836138827858074880435486691657048648888521450834087266645883605192157446983094600039002908416044879997741149769445560580819376227203632308328587915719667) (12470930685096715451594950771285078087423698450524186481725382260289411424202268366458330552136790801476073248432472402455463979747441174685632256540672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12470930685096715451594950771285078087423698450524186481725382260289411424202268366458330552136790801476073248432472402455463979747441174685632256540672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1469428240652 : Int) * 12470930685096715451594950771285078087423698450524186481725382260289411424202268366458330552136790801476073248432472402455463979747441174685632256540672000000000000000000000 ≤ (16666615680065975888050382741833931232197567681891755625217230272293885833276225369451781183885420414614533443553029600876375858851368551580056764682757064832652696937794573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11638761243211296397660965439350802100001377501711246142833172587719844694536242741002713692563167990171750269219496164617609175910824203998031951915787846150921574728859648 rfl
  have hInt115 : (16666615680065975888050382741833931232197567681891755625217230272293885833276225369451781183885420414614533443553029600876375858851368551580056764682757064832652696937794573 : Int) * 1099511627776 < ((1469428240652 : Int)+1) * 12470930685096715451594950771285078087423698450524186481725382260289411424202268366458330552136790801476073248432472402455463979747441174685632256540672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 832169441885419053933985331934275987422320948812940338892209672569566729666025625455616859573622811304322979212976237837854803836616970687600304624884153849078425271140351 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082P01LogY) * q11EdgeS004G001082P01LogP6) / ((1 : Rat) - (q11EdgeS004G001082P01LogY ^ 2))))) + ((q11EdgeS004G001082P01LogK : Rat) * L2.lo))) = N3.frac (1469428240652) 1099511627776 := root129_rdn_cert (1469428240652 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12470930685096715451594950771285078087423698450524186481725382260289411424202268366458330552136790801476073248432472402455463979747441174685632256540672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1469428240654 : Int)-1) * 12470930685096715451594950771285078087423698450524186481725382260289411424202268366458330552136790801476073248432472402455463979747441174685632256540672000000000000000000000 < (16666615680077897959836138827858074880435486691657048648888521450834087266645883605192157446983094600039002908416044879997741149769445560580819376227203632308328587915719667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12276287113733578221370881378591208566469051217625322937514107786631764778039419939780166836179652001437243427078361839004786826313285273907614473611334021088454161666670591 rfl
  have hInt119 : (16666615680077897959836138827858074880435486691657048648888521450834087266645883605192157446983094600039002908416044879997741149769445560580819376227203632308328587915719667 : Int) * 1099511627776 ≤ (1469428240654 : Int) * 12470930685096715451594950771285078087423698450524186481725382260289411424202268366458330552136790801476073248432472402455463979747441174685632256540672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194643571363137230224069392693869520954647232898863544211274473657646646162848426678163715957138800038829821354110563450677153434155900778017782929337978911545838333329408 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P01LogY) * q11EdgeS004G001082P01LogP6) / ((1 : Rat) - (q11EdgeS004G001082P01LogY ^ 2))))) + ((q11EdgeS004G001082P01LogUp - q11EdgeS004G001082P01LogDown) / q11EdgeS004G001082P01LogDown)) + ((q11EdgeS004G001082P01LogK : Rat) * L2.hi))) = N3.frac (1469428240654) 1099511627776 := root129_rup_cert (1469428240654 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G001082P01LogPositive.lo = N3.frac (367357060163) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G001082P01LogPositive.hi = N3.frac (734714120327) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1469428240652 : Int) * 274877906944 = (367357060163 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082P01LogY) * q11EdgeS004G001082P01LogP6) / ((1 : Rat) - (q11EdgeS004G001082P01LogY ^ 2))))) + ((q11EdgeS004G001082P01LogK : Rat) * L2.lo))) = q11EdgeS004G001082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1469428240654 : Int) * 549755813888 = (734714120327 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G001082P01LogY * q11EdgeS004G001082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P01LogY) * q11EdgeS004G001082P01LogP6) / ((1 : Rat) - (q11EdgeS004G001082P01LogY ^ 2))))) + ((q11EdgeS004G001082P01LogUp - q11EdgeS004G001082P01LogDown) / q11EdgeS004G001082P01LogDown)) + ((q11EdgeS004G001082P01LogK : Rat) * L2.hi))) = q11EdgeS004G001082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G001082P01LogValue : QI := ⟨((367357060163 : Rat) / 274877906944), ((734714120327 : Rat) / 549755813888)⟩
theorem q11EdgeS004G001082P01LogValue_exact : logI q11EdgeS004G001082P01LogArgument = q11EdgeS004G001082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G001082P01LogArgument q11EdgeS004G001082P01LogK q11EdgeS004G001082P01LogPositive q11EdgeS004G001082P01LogValue q11EdgeS004G001082P01LogK_exact q11EdgeS004G001082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P01LogArgument = N3.frac (27116130211813536810907655247228264654377329) (7125583104799800175482379784773771506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7125583104799800175482379784773771506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7125583104799800175482379784773771506249999 rfl
  have hInt7 : (0 : Int) * 7125583104799800175482379784773771506250000 < (27116130211813536810907655247228264654377329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27116130211813536810907655247228264654377328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G001082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082P01LogPositive.lo = N3.frac (367357060163) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G001082P01LogPositive.hi = N3.frac (734714120327) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G001082P01LogValue.lo = N3.frac (367357060163) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G001082P01LogValue.hi = N3.frac (734714120327) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (367357060163 : Int) * 274877906944 = (367357060163 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G001082P01LogPositive.lo = q11EdgeS004G001082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (734714120327 : Int) * 549755813888 = (734714120327 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G001082P01LogPositive.hi = q11EdgeS004G001082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G001082P01AtanMagnitude : Rat := ((4989542261430189517927 : Rat) / 1490167182975000000000)
def q11EdgeS004G001082P01AtanReduced : Rat := ((1490167182975000000000 : Rat) / 4989542261430189517927)
def q11EdgeS004G001082P01AtanRatio : Rat := ((971126470469810482073 : Rat) / 21448336228695758071708)
def q11EdgeS004G001082P01AtanDown : Rat := ((24891554173 : Rat) / 549755813888)
def q11EdgeS004G001082P01AtanUp : Rat := ((49783108347 : Rat) / 1099511627776)
def q11EdgeS004G001082P01AtanIndex : Nat := 1
theorem q11EdgeS004G001082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G001082P01AtanArgument = q11EdgeS004G001082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G001082P01AtanArgument = N3.frac (4989542261430189517927) (1490167182975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1490167182975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1490167182974999999999 rfl
  have hInt5 : (0 : Int) * 1490167182975000000000 ≤ (4989542261430189517927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4989542261430189517927 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G001082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G001082P01AtanMagnitude = N3.frac (4989542261430189517927) (1490167182975000000000) := rfl
  have hInt8 : (1490167182975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1490167182975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4989542261430189517927 : Int) * 1490167182975000000000 = (4989542261430189517927 : Int) * 1490167182975000000000 := rfl
  have hBridge11 : q11EdgeS004G001082P01AtanArgument = q11EdgeS004G001082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G001082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G001082P01AtanMagnitude = q11EdgeS004G001082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G001082P01AtanMagnitude = N3.frac (4989542261430189517927) (1490167182975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1490167182975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1490167182974999999999 rfl
  have hInt5 : (1 : Int) * 1490167182975000000000 < (4989542261430189517927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3499375078455189517926 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G001082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1490167182975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4989542261430189517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4989542261430189517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1490167182975000000000 * (4989542261430189517927 : Int) = (1490167182975000000000 : Int) * 1 * (4989542261430189517927 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G001082P01AtanMagnitude) = N3.frac (1490167182975000000000) (4989542261430189517927) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G001082P01AtanReduced = N3.frac (1490167182975000000000) (4989542261430189517927) := rfl
  have hInt14 : (4989542261430189517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4989542261430189517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1490167182975000000000 : Int) * 4989542261430189517927 = (1490167182975000000000 : Int) * 4989542261430189517927 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G001082P01AtanMagnitude) = q11EdgeS004G001082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G001082P01AtanIndex_exact : atIdx q11EdgeS004G001082P01AtanReduced = q11EdgeS004G001082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G001082P01AtanReduced = N3.frac (1490167182975000000000) (4989542261430189517927) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4989542261430189517927 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4989542261430189517926 rfl
  have hInt12 : (1 : Int) * 4989542261430189517927 ≤ (1490167182975000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6931795202369810482073 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G001082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (4989542261430189517927 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4989542261430189517926 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1490167182975000000000 : Int) * 8 < (3 : Int) * 4989542261430189517927 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3047289320490568553780 rfl
  have hBridge25 : q11EdgeS004G001082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G001082P01AtanIndex]
theorem q11EdgeS004G001082P01AtanRatio_exact : (q11EdgeS004G001082P01AtanReduced - (q11EdgeS004G001082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G001082P01AtanReduced * ((q11EdgeS004G001082P01AtanIndex : Rat) / 4)) = q11EdgeS004G001082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G001082P01AtanReduced = N3.frac (1490167182975000000000) (4989542261430189517927) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G001082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G001082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G001082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G001082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4989542261430189517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19958169045720758071708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1490167182975000000000 : Int) * 4 - (1 : Int) * 4989542261430189517927) * (19958169045720758071708 : Int) = (971126470469810482073 : Int) * 4989542261430189517927 * 4 := rfl
  have hBridge16 : (q11EdgeS004G001082P01AtanReduced - ((q11EdgeS004G001082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (971126470469810482073) (19958169045720758071708) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4989542261430189517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4989542261430189517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1490167182975000000000 : Int) * (1 : Int) * (4989542261430189517927 : Int) = (372541795743750000000 : Int) * 4989542261430189517927 * 4 := rfl
  have hBridge22 : (q11EdgeS004G001082P01AtanReduced * ((q11EdgeS004G001082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (372541795743750000000) (4989542261430189517927) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4989542261430189517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4989542261430189517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4989542261430189517927 + (372541795743750000000 : Int) * 1) * (4989542261430189517927 : Int) = (5362084057173939517927 : Int) * 1 * 4989542261430189517927 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G001082P01AtanReduced * ((q11EdgeS004G001082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5362084057173939517927) (4989542261430189517927) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19958169045720758071708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4989542261430189517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21448336228695758071708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5362084057173939517927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (971126470469810482073 : Int) * 4989542261430189517927 * (21448336228695758071708 : Int) = (971126470469810482073 : Int) * 19958169045720758071708 * (5362084057173939517927 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082P01AtanReduced - ((q11EdgeS004G001082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082P01AtanReduced * ((q11EdgeS004G001082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (971126470469810482073) (21448336228695758071708) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G001082P01AtanRatio = N3.frac (971126470469810482073) (21448336228695758071708) := rfl
  have hInt35 : (21448336228695758071708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21448336228695758071708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (971126470469810482073 : Int) * 21448336228695758071708 = (971126470469810482073 : Int) * 21448336228695758071708 := rfl
  have hBridge38 : ((q11EdgeS004G001082P01AtanReduced - ((q11EdgeS004G001082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082P01AtanReduced * ((q11EdgeS004G001082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G001082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G001082P01AtanDown_exact : rdn q11EdgeS004G001082P01AtanRatio = q11EdgeS004G001082P01AtanDown := by
  have hBridge1 : q11EdgeS004G001082P01AtanRatio = N3.frac (971126470469810482073) (21448336228695758071708) := rfl
  have hInt2 : 0 < (21448336228695758071708 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49783108346 : Int) * 21448336228695758071708 ≤ (971126470469810482073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8024960255868095584680 rfl
  have hInt4 : (971126470469810482073 : Int) * 1099511627776 < ((49783108346 : Int)+1) * 21448336228695758071708 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13423375972827662487027 rfl
  have hBridge5 : (rdn q11EdgeS004G001082P01AtanRatio) = N3.frac (49783108346) 1099511627776 := root129_rdn_cert (49783108346 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082P01AtanDown = N3.frac (24891554173) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49783108346 : Int) * 549755813888 = (24891554173 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G001082P01AtanRatio) = q11EdgeS004G001082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G001082P01AtanUp_exact : rup q11EdgeS004G001082P01AtanRatio = q11EdgeS004G001082P01AtanUp := by
  have hBridge1 : q11EdgeS004G001082P01AtanRatio = N3.frac (971126470469810482073) (21448336228695758071708) := rfl
  have hInt2 : 0 < (21448336228695758071708 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49783108347 : Int)-1) * 21448336228695758071708 < (971126470469810482073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8024960255868095584679 rfl
  have hInt4 : (971126470469810482073 : Int) * 1099511627776 ≤ (49783108347 : Int) * 21448336228695758071708 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13423375972827662487028 rfl
  have hBridge5 : (rup q11EdgeS004G001082P01AtanRatio) = N3.frac (49783108347) 1099511627776 := root129_rup_cert (49783108347 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082P01AtanUp = N3.frac (49783108347) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49783108347 : Int) * 1099511627776 = (49783108347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G001082P01AtanRatio) = q11EdgeS004G001082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G001082P01AtanH0 : Rat := ((8731825261005373726137918469128805440995648386095206415373898391744391294280002338436708285407929708370228119754715225357 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G001082P01AtanH1 : Rat := ((9625136326594504121295462534410057084349865298533364584273530734176653615620222434975163665767707 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G001082P01AtanH2 : Rat := ((19103670601563522621074605092698371210866505931528668419788582059120138237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G001082P01AtanH3 : Rat := ((9028646590268747428009494578861995957747575117295 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G001082P01AtanH4 : Rat := ((3318969698717903687016623 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G001082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082P01AtanP1 : Rat := ((619589469147393713929 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G001082P01AtanP2 : Rat := ((383891110278349146916138934307783888617041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G001082P01AtanP3 : Rat := ((237854889227765926622626695560924276751567999658004340588464089 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G001082P01AtanP4 : Rat := ((147372384550743626031857552400206774085778508863846930128684274040815100451555595681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G001082P01AtanP5 : Rat := ((91310377510780809897720083174843560164964671338609880778445636251431253461093933537909467581844501940649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G001082P01AtanP6 : Rat := ((56574948329552799441491352452424641289470990914731518045345008670382452760885452529328988760391715939435271338582504042599921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G001082P01AtanH6_exact : hsum (-q11EdgeS004G001082P01AtanDown ^ 2) 6 0 = q11EdgeS004G001082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G001082P01AtanDown = N3.frac (24891554173) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24891554173 : Int) * (24891554173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619589469147393713929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P01AtanDown ^ 2) = (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) := pow_two q11EdgeS004G001082P01AtanDown
  have hBridge8 : (q11EdgeS004G001082P01AtanDown ^ 2) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P01AtanDown ^ 2)) = N3.frac (-619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G001082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G001082P01AtanH5_exact : hsum (-q11EdgeS004G001082P01AtanDown ^ 2) 5 1 = q11EdgeS004G001082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G001082P01AtanDown = N3.frac (24891554173) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24891554173 : Int) * (24891554173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619589469147393713929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P01AtanDown ^ 2) = (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) := pow_two q11EdgeS004G001082P01AtanDown
  have hBridge8 : (q11EdgeS004G001082P01AtanDown ^ 2) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P01AtanDown ^ 2)) = N3.frac (-619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-619589469147393713929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P01AtanDown ^ 2)) * q11EdgeS004G001082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082P01AtanDown ^ 2)) * q11EdgeS004G001082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082P01AtanDown ^ 2)) * q11EdgeS004G001082P01AtanH6)) = q11EdgeS004G001082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P01AtanDown ^ 2) 5 0 q11EdgeS004G001082P01AtanH6 q11EdgeS004G001082P01AtanH5 q11EdgeS004G001082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5a841a783aa7e4a3 : q11EdgeS004G001082P01AtanH4 = N3.frac (3318969698717903687016623) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G001082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P01AtanH4_exact : hsum (-q11EdgeS004G001082P01AtanDown ^ 2) 4 2 = q11EdgeS004G001082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G001082P01AtanDown = N3.frac (24891554173) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24891554173 : Int) * (24891554173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619589469147393713929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P01AtanDown ^ 2) = (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) := pow_two q11EdgeS004G001082P01AtanDown
  have hBridge8 : (q11EdgeS004G001082P01AtanDown ^ 2) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P01AtanDown ^ 2)) = N3.frac (-619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P01AtanH4 = N3.frac (3318969698717903687016623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5a841a783aa7e4a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-619589469147393713929 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-619589469147393713929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P01AtanDown ^ 2)) * q11EdgeS004G001082P01AtanH5) = N3.frac (-619589469147393713929) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-619589469147393713929 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318969698717903687016623 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082P01AtanDown ^ 2)) * q11EdgeS004G001082P01AtanH5)) = N3.frac (3318969698717903687016623) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318969698717903687016623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318969698717903687016623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082P01AtanDown ^ 2)) * q11EdgeS004G001082P01AtanH5)) = q11EdgeS004G001082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P01AtanDown ^ 2) 4 1 q11EdgeS004G001082P01AtanH5 q11EdgeS004G001082P01AtanH4 q11EdgeS004G001082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dcbe5633201c72e5 : q11EdgeS004G001082P01AtanH3 = N3.frac (9028646590268747428009494578861995957747575117295) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G001082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P01AtanH3_exact : hsum (-q11EdgeS004G001082P01AtanDown ^ 2) 3 3 = q11EdgeS004G001082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G001082P01AtanDown = N3.frac (24891554173) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24891554173 : Int) * (24891554173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619589469147393713929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P01AtanDown ^ 2) = (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) := pow_two q11EdgeS004G001082P01AtanDown
  have hBridge8 : (q11EdgeS004G001082P01AtanDown ^ 2) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P01AtanDown ^ 2)) = N3.frac (-619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P01AtanH3 = N3.frac (9028646590268747428009494578861995957747575117295) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dcbe5633201c72e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P01AtanH4 = N3.frac (3318969698717903687016623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5a841a783aa7e4a3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-619589469147393713929 : Int) * (3318969698717903687016623 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2056398673744911196543617652857889481929641767 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P01AtanDown ^ 2)) * q11EdgeS004G001082P01AtanH4) = N3.frac (-2056398673744911196543617652857889481929641767) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2056398673744911196543617652857889481929641767 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9028646590268747428009494578861995957747575117295 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082P01AtanDown ^ 2)) * q11EdgeS004G001082P01AtanH4)) = N3.frac (9028646590268747428009494578861995957747575117295) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9028646590268747428009494578861995957747575117295 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9028646590268747428009494578861995957747575117295 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082P01AtanDown ^ 2)) * q11EdgeS004G001082P01AtanH4)) = q11EdgeS004G001082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P01AtanDown ^ 2) 3 2 q11EdgeS004G001082P01AtanH4 q11EdgeS004G001082P01AtanH3 q11EdgeS004G001082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_58c67a1169f187f3 : q11EdgeS004G001082P01AtanH2 = N3.frac (19103670601563522621074605092698371210866505931528668419788582059120138237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G001082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P01AtanH2_exact : hsum (-q11EdgeS004G001082P01AtanDown ^ 2) 2 4 = q11EdgeS004G001082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G001082P01AtanDown = N3.frac (24891554173) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24891554173 : Int) * (24891554173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619589469147393713929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P01AtanDown ^ 2) = (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) := pow_two q11EdgeS004G001082P01AtanDown
  have hBridge8 : (q11EdgeS004G001082P01AtanDown ^ 2) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P01AtanDown ^ 2)) = N3.frac (-619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P01AtanH2 = N3.frac (19103670601563522621074605092698371210866505931528668419788582059120138237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_58c67a1169f187f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P01AtanH3 = N3.frac (9028646590268747428009494578861995957747575117295) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dcbe5633201c72e5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-619589469147393713929 : Int) * (9028646590268747428009494578861995957747575117295 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5594054347984039538907631506708668665593627865528622224387017850302055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P01AtanDown ^ 2)) * q11EdgeS004G001082P01AtanH3) = N3.frac (-5594054347984039538907631506708668665593627865528622224387017850302055) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5594054347984039538907631506708668665593627865528622224387017850302055 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19103670601563522621074605092698371210866505931528668419788582059120138237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082P01AtanDown ^ 2)) * q11EdgeS004G001082P01AtanH3)) = N3.frac (19103670601563522621074605092698371210866505931528668419788582059120138237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19103670601563522621074605092698371210866505931528668419788582059120138237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19103670601563522621074605092698371210866505931528668419788582059120138237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082P01AtanDown ^ 2)) * q11EdgeS004G001082P01AtanH3)) = q11EdgeS004G001082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P01AtanDown ^ 2) 2 3 q11EdgeS004G001082P01AtanH3 q11EdgeS004G001082P01AtanH2 q11EdgeS004G001082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b91ed2fec37c0314 : q11EdgeS004G001082P01AtanH1 = N3.frac (9625136326594504121295462534410057084349865298533364584273530734176653615620222434975163665767707) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G001082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P01AtanH1_exact : hsum (-q11EdgeS004G001082P01AtanDown ^ 2) 1 5 = q11EdgeS004G001082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G001082P01AtanDown = N3.frac (24891554173) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24891554173 : Int) * (24891554173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619589469147393713929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P01AtanDown ^ 2) = (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) := pow_two q11EdgeS004G001082P01AtanDown
  have hBridge8 : (q11EdgeS004G001082P01AtanDown ^ 2) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P01AtanDown ^ 2)) = N3.frac (-619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P01AtanH1 = N3.frac (9625136326594504121295462534410057084349865298533364584273530734176653615620222434975163665767707) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b91ed2fec37c0314
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P01AtanH2 = N3.frac (19103670601563522621074605092698371210866505931528668419788582059120138237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_58c67a1169f187f3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-619589469147393713929 : Int) * (19103670601563522621074605092698371210866505931528668419788582059120138237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-11836433126789414510201803972101870205305495692939905135973394865001787804151921573747312403173 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P01AtanDown ^ 2)) * q11EdgeS004G001082P01AtanH2) = N3.frac (-11836433126789414510201803972101870205305495692939905135973394865001787804151921573747312403173) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-11836433126789414510201803972101870205305495692939905135973394865001787804151921573747312403173 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9625136326594504121295462534410057084349865298533364584273530734176653615620222434975163665767707 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082P01AtanDown ^ 2)) * q11EdgeS004G001082P01AtanH2)) = N3.frac (9625136326594504121295462534410057084349865298533364584273530734176653615620222434975163665767707) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9625136326594504121295462534410057084349865298533364584273530734176653615620222434975163665767707 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9625136326594504121295462534410057084349865298533364584273530734176653615620222434975163665767707 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082P01AtanDown ^ 2)) * q11EdgeS004G001082P01AtanH2)) = q11EdgeS004G001082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P01AtanDown ^ 2) 1 4 q11EdgeS004G001082P01AtanH2 q11EdgeS004G001082P01AtanH1 q11EdgeS004G001082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7bd1e35561787950 : q11EdgeS004G001082P01AtanH0 = N3.frac (8731825261005373726137918469128805440995648386095206415373898391744391294280002338436708285407929708370228119754715225357) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G001082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P01AtanH0_exact : hsum (-q11EdgeS004G001082P01AtanDown ^ 2) 0 6 = q11EdgeS004G001082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G001082P01AtanDown = N3.frac (24891554173) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24891554173 : Int) * (24891554173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619589469147393713929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P01AtanDown ^ 2) = (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) := pow_two q11EdgeS004G001082P01AtanDown
  have hBridge8 : (q11EdgeS004G001082P01AtanDown ^ 2) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P01AtanDown ^ 2)) = N3.frac (-619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P01AtanH0 = N3.frac (8731825261005373726137918469128805440995648386095206415373898391744391294280002338436708285407929708370228119754715225357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7bd1e35561787950
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P01AtanH1 = N3.frac (9625136326594504121295462534410057084349865298533364584273530734176653615620222434975163665767707) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b91ed2fec37c0314
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-619589469147393713929 : Int) * (9625136326594504121295462534410057084349865298533364584273530734176653615620222434975163665767707 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-5963633107065983977081463479042356418834594523211037710315153581139965767219086750519399275349184135049703375724290803 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P01AtanDown ^ 2)) * q11EdgeS004G001082P01AtanH1) = N3.frac (-5963633107065983977081463479042356418834594523211037710315153581139965767219086750519399275349184135049703375724290803) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-5963633107065983977081463479042356418834594523211037710315153581139965767219086750519399275349184135049703375724290803 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8731825261005373726137918469128805440995648386095206415373898391744391294280002338436708285407929708370228119754715225357 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082P01AtanDown ^ 2)) * q11EdgeS004G001082P01AtanH1)) = N3.frac (8731825261005373726137918469128805440995648386095206415373898391744391294280002338436708285407929708370228119754715225357) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8731825261005373726137918469128805440995648386095206415373898391744391294280002338436708285407929708370228119754715225357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8731825261005373726137918469128805440995648386095206415373898391744391294280002338436708285407929708370228119754715225357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082P01AtanDown ^ 2)) * q11EdgeS004G001082P01AtanH1)) = q11EdgeS004G001082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P01AtanDown ^ 2) 0 5 q11EdgeS004G001082P01AtanH1 q11EdgeS004G001082P01AtanH0 q11EdgeS004G001082P01AtanH1_exact hBridge33
theorem q11EdgeS004G001082P01AtanP0_exact : (q11EdgeS004G001082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G001082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G001082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9529ca5fedc11ce3 : q11EdgeS004G001082P01AtanP1 = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G001082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P01AtanP1_exact : (q11EdgeS004G001082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G001082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G001082P01AtanP1 = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9529ca5fedc11ce3
  have hBridge2 : q11EdgeS004G001082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082P01AtanDown = N3.frac (24891554173) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24891554173 : Int) * (24891554173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619589469147393713929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P01AtanDown ^ 2) = (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) := pow_two q11EdgeS004G001082P01AtanDown
  have hBridge10 : (q11EdgeS004G001082P01AtanDown ^ 2) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (619589469147393713929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619589469147393713929 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P01AtanP0 * (q11EdgeS004G001082P01AtanDown ^ 2)) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (619589469147393713929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (619589469147393713929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P01AtanP0 * (q11EdgeS004G001082P01AtanDown ^ 2)) = q11EdgeS004G001082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P01AtanDown ^ 2) 0 q11EdgeS004G001082P01AtanP0 q11EdgeS004G001082P01AtanP1 q11EdgeS004G001082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c4de63b192c8ba49 : q11EdgeS004G001082P01AtanP2 = N3.frac (383891110278349146916138934307783888617041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G001082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P01AtanP2_exact : (q11EdgeS004G001082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G001082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G001082P01AtanP2 = N3.frac (383891110278349146916138934307783888617041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c4de63b192c8ba49
  have hBridge2 : q11EdgeS004G001082P01AtanP1 = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9529ca5fedc11ce3
  have hBridge3 : q11EdgeS004G001082P01AtanDown = N3.frac (24891554173) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24891554173 : Int) * (24891554173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619589469147393713929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P01AtanDown ^ 2) = (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) := pow_two q11EdgeS004G001082P01AtanDown
  have hBridge10 : (q11EdgeS004G001082P01AtanDown ^ 2) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (619589469147393713929 : Int) * (619589469147393713929 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (383891110278349146916138934307783888617041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P01AtanP1 * (q11EdgeS004G001082P01AtanDown ^ 2)) = N3.frac (383891110278349146916138934307783888617041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (383891110278349146916138934307783888617041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (383891110278349146916138934307783888617041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P01AtanP1 * (q11EdgeS004G001082P01AtanDown ^ 2)) = q11EdgeS004G001082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P01AtanDown ^ 2) 1 q11EdgeS004G001082P01AtanP1 q11EdgeS004G001082P01AtanP2 q11EdgeS004G001082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5f9d533c5c743913 : q11EdgeS004G001082P01AtanP3 = N3.frac (237854889227765926622626695560924276751567999658004340588464089) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G001082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P01AtanP3_exact : (q11EdgeS004G001082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G001082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G001082P01AtanP3 = N3.frac (237854889227765926622626695560924276751567999658004340588464089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5f9d533c5c743913
  have hBridge2 : q11EdgeS004G001082P01AtanP2 = N3.frac (383891110278349146916138934307783888617041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c4de63b192c8ba49
  have hBridge3 : q11EdgeS004G001082P01AtanDown = N3.frac (24891554173) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24891554173 : Int) * (24891554173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619589469147393713929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P01AtanDown ^ 2) = (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) := pow_two q11EdgeS004G001082P01AtanDown
  have hBridge10 : (q11EdgeS004G001082P01AtanDown ^ 2) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (383891110278349146916138934307783888617041 : Int) * (619589469147393713929 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (237854889227765926622626695560924276751567999658004340588464089 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P01AtanP2 * (q11EdgeS004G001082P01AtanDown ^ 2)) = N3.frac (237854889227765926622626695560924276751567999658004340588464089) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (237854889227765926622626695560924276751567999658004340588464089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (237854889227765926622626695560924276751567999658004340588464089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P01AtanP2 * (q11EdgeS004G001082P01AtanDown ^ 2)) = q11EdgeS004G001082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P01AtanDown ^ 2) 2 q11EdgeS004G001082P01AtanP2 q11EdgeS004G001082P01AtanP3 q11EdgeS004G001082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_21607945952b6f1a : q11EdgeS004G001082P01AtanP4 = N3.frac (147372384550743626031857552400206774085778508863846930128684274040815100451555595681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G001082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P01AtanP4_exact : (q11EdgeS004G001082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G001082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G001082P01AtanP4 = N3.frac (147372384550743626031857552400206774085778508863846930128684274040815100451555595681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_21607945952b6f1a
  have hBridge2 : q11EdgeS004G001082P01AtanP3 = N3.frac (237854889227765926622626695560924276751567999658004340588464089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5f9d533c5c743913
  have hBridge3 : q11EdgeS004G001082P01AtanDown = N3.frac (24891554173) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24891554173 : Int) * (24891554173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619589469147393713929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P01AtanDown ^ 2) = (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) := pow_two q11EdgeS004G001082P01AtanDown
  have hBridge10 : (q11EdgeS004G001082P01AtanDown ^ 2) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (237854889227765926622626695560924276751567999658004340588464089 : Int) * (619589469147393713929 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (147372384550743626031857552400206774085778508863846930128684274040815100451555595681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P01AtanP3 * (q11EdgeS004G001082P01AtanDown ^ 2)) = N3.frac (147372384550743626031857552400206774085778508863846930128684274040815100451555595681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147372384550743626031857552400206774085778508863846930128684274040815100451555595681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (147372384550743626031857552400206774085778508863846930128684274040815100451555595681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P01AtanP3 * (q11EdgeS004G001082P01AtanDown ^ 2)) = q11EdgeS004G001082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P01AtanDown ^ 2) 3 q11EdgeS004G001082P01AtanP3 q11EdgeS004G001082P01AtanP4 q11EdgeS004G001082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e6a20f52c7ebc052 : q11EdgeS004G001082P01AtanP5 = N3.frac (91310377510780809897720083174843560164964671338609880778445636251431253461093933537909467581844501940649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G001082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P01AtanP5_exact : (q11EdgeS004G001082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G001082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G001082P01AtanP5 = N3.frac (91310377510780809897720083174843560164964671338609880778445636251431253461093933537909467581844501940649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e6a20f52c7ebc052
  have hBridge2 : q11EdgeS004G001082P01AtanP4 = N3.frac (147372384550743626031857552400206774085778508863846930128684274040815100451555595681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_21607945952b6f1a
  have hBridge3 : q11EdgeS004G001082P01AtanDown = N3.frac (24891554173) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24891554173 : Int) * (24891554173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619589469147393713929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P01AtanDown ^ 2) = (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) := pow_two q11EdgeS004G001082P01AtanDown
  have hBridge10 : (q11EdgeS004G001082P01AtanDown ^ 2) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147372384550743626031857552400206774085778508863846930128684274040815100451555595681 : Int) * (619589469147393713929 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (91310377510780809897720083174843560164964671338609880778445636251431253461093933537909467581844501940649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P01AtanP4 * (q11EdgeS004G001082P01AtanDown ^ 2)) = N3.frac (91310377510780809897720083174843560164964671338609880778445636251431253461093933537909467581844501940649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91310377510780809897720083174843560164964671338609880778445636251431253461093933537909467581844501940649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (91310377510780809897720083174843560164964671338609880778445636251431253461093933537909467581844501940649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P01AtanP4 * (q11EdgeS004G001082P01AtanDown ^ 2)) = q11EdgeS004G001082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P01AtanDown ^ 2) 4 q11EdgeS004G001082P01AtanP4 q11EdgeS004G001082P01AtanP5 q11EdgeS004G001082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eee744a13c2d6604 : q11EdgeS004G001082P01AtanP6 = N3.frac (56574948329552799441491352452424641289470990914731518045345008670382452760885452529328988760391715939435271338582504042599921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G001082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P01AtanP6_exact : (q11EdgeS004G001082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G001082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G001082P01AtanP6 = N3.frac (56574948329552799441491352452424641289470990914731518045345008670382452760885452529328988760391715939435271338582504042599921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_eee744a13c2d6604
  have hBridge2 : q11EdgeS004G001082P01AtanP5 = N3.frac (91310377510780809897720083174843560164964671338609880778445636251431253461093933537909467581844501940649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e6a20f52c7ebc052
  have hBridge3 : q11EdgeS004G001082P01AtanDown = N3.frac (24891554173) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24891554173 : Int) * (24891554173 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619589469147393713929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P01AtanDown ^ 2) = (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanDown) := pow_two q11EdgeS004G001082P01AtanDown
  have hBridge10 : (q11EdgeS004G001082P01AtanDown ^ 2) = N3.frac (619589469147393713929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91310377510780809897720083174843560164964671338609880778445636251431253461093933537909467581844501940649 : Int) * (619589469147393713929 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (56574948329552799441491352452424641289470990914731518045345008670382452760885452529328988760391715939435271338582504042599921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P01AtanP5 * (q11EdgeS004G001082P01AtanDown ^ 2)) = N3.frac (56574948329552799441491352452424641289470990914731518045345008670382452760885452529328988760391715939435271338582504042599921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56574948329552799441491352452424641289470990914731518045345008670382452760885452529328988760391715939435271338582504042599921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (56574948329552799441491352452424641289470990914731518045345008670382452760885452529328988760391715939435271338582504042599921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P01AtanP5 * (q11EdgeS004G001082P01AtanDown ^ 2)) = q11EdgeS004G001082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P01AtanDown ^ 2) 5 q11EdgeS004G001082P01AtanP5 q11EdgeS004G001082P01AtanP6 q11EdgeS004G001082P01AtanP5_exact hBridge19
def q11EdgeS004G001082P01AtanSeries : QI := ⟨((853964985637937534634426881847026646522744088785885152076526713863402379555583256254069794474580581723211669152603868461901697108319094892342547589097603947 : Rat) / (45045 * 2 ^ 507)), ((853964985655102969619224971548619469364404987940479104168776254755995373223543984400734653052889635601659210024975750719082086377717925307823540889504693397 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G001082P01AtanShifted : QI := ⟨((522383739189714193617049725458332723888945806859753330014112896782201468490427003052918954468514637825478312590466925261765277625456033014904258807019628107006472322439547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((522383739191351217068143900698311451300078180326946489906006168512565268172012609839999031389426950009008649695972858314157186469941265551747101126375697459890986080380549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G001082P01AtanPositive : QI := ⟨((2304932298218377412078946996257913946274315473717478138742404760036338193032174603613199936835656955201767330040093193249591497057858062500877871038982572088874262910359931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2304932298220014435539040797958627641369453226206497421913814550380227984745149056816044805434977993296230095203998806035800647765534575762733542418464948053702574490887813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G001082P01AtanValue : QI := ⟨((1408002806663 : Rat) / 1099511627776), ((1408002806665 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fe648d501d5798f8 : q11EdgeS004G001082P01AtanSeries.lo = N3.frac (853964985637937534634426881847026646522744088785885152076526713863402379555583256254069794474580581723211669152603868461901697108319094892342547589097603947) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d856da35a1dc4630 : q11EdgeS004G001082P01AtanSeries.hi = N3.frac (853964985655102969619224971548619469364404987940479104168776254755995373223543984400734653052889635601659210024975750719082086377717925307823540889504693397) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P01AtanSeries_exact : atser q11EdgeS004G001082P01AtanRatio = q11EdgeS004G001082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G001082P01AtanRatio q11EdgeS004G001082P01AtanDown q11EdgeS004G001082P01AtanUp q11EdgeS004G001082P01AtanH0 q11EdgeS004G001082P01AtanP6 q11EdgeS004G001082P01AtanSeries
    q11EdgeS004G001082P01AtanDown_exact q11EdgeS004G001082P01AtanUp_exact q11EdgeS004G001082P01AtanH0_exact q11EdgeS004G001082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P01AtanDown = N3.frac (24891554173) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G001082P01AtanUp = N3.frac (49783108347) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G001082P01AtanH0 = N3.frac (8731825261005373726137918469128805440995648386095206415373898391744391294280002338436708285407929708370228119754715225357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7bd1e35561787950
  have hBridge7 : q11EdgeS004G001082P01AtanP6 = N3.frac (56574948329552799441491352452424641289470990914731518045345008670382452760885452529328988760391715939435271338582504042599921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_eee744a13c2d6604
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (24891554173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24891554173 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G001082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (24891554173 : Int) * (8731825261005373726137918469128805440995648386095206415373898391744391294280002338436708285407929708370228119754715225357 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (217348701513485124548272863643776888749320336859748850423896531868303091870480263237764004418029427739673624783242425504161668764761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanH0) = N3.frac (217348701513485124548272863643776888749320336859748850423896531868303091870480263237764004418029427739673624783242425504161668764761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24891554173 : Int) * (56574948329552799441491352452424641289470990914731518045345008670382452760885452529328988760391715939435271338582504042599921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1408238391179739364161686143480564363856959744866030405176232353793979523526193657081412395068598514006880643551280624406367433337020333 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanP6) = N3.frac (1408238391179739364161686143480564363856959744866030405176232353793979523526193657081412395068598514006880643551280624406367433337020333) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1408238391179739364161686143480564363856959744866030405176232353793979523526193657081412395068598514006880643551280624406367433337020333 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1408238391179739364161686143480564363856959744866030405176232353793979523526193657081412395068598514006880643551280624406367433337020333 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanP6) / (13 : Rat)) = N3.frac (1408238391179739364161686143480564363856959744866030405176232353793979523526193657081412395068598514006880643551280624406367433337020333) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((217348701513485124548272863643776888749320336859748850423896531868303091870480263237764004418029427739673624783242425504161668764761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1408238391179739364161686143480564363856959744866030405176232353793979523526193657081412395068598514006880643551280624406367433337020333 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (853964985637937534634426881847026646522744088785885152076526713863402379555583256254069794474580581723211669152603868461901697108319094892342547589097603947 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanH0) - ((q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanP6) / (13 : Rat))) = N3.frac (853964985637937534634426881847026646522744088785885152076526713863402379555583256254069794474580581723211669152603868461901697108319094892342547589097603947) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((217348701513485124548272863643776888749320336859748850423896531868303091870480263237764004418029427739673624783242425504161668764761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1408238391179739364161686143480564363856959744866030405176232353793979523526193657081412395068598514006880643551280624406367433337020333 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (853964985637937544393518932722620440163229063106196193605257745784993087426873468046347892511102625297399566977991570529584556918693822028468860614648511637 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanH0) + ((q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanP6) / (13 : Rat))) = N3.frac (853964985637937544393518932722620440163229063106196193605257745784993087426873468046347892511102625297399566977991570529584556918693822028468860614648511637) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((49783108347 : Int) * 549755813888 - (24891554173 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G001082P01AtanUp - q11EdgeS004G001082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((853964985637937544393518932722620440163229063106196193605257745784993087426873468046347892511102625297399566977991570529584556918693822028468860614648511637 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (853964985655102969619224971548619469364404987940479104168776254755995373223543984400734653052889635601659210024975750719082086377717925307823540889504693397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanH0) + ((q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G001082P01AtanUp - q11EdgeS004G001082P01AtanDown)) = N3.frac (853964985655102969619224971548619469364404987940479104168776254755995373223543984400734653052889635601659210024975750719082086377717925307823540889504693397) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G001082P01AtanSeries.lo = N3.frac (853964985637937534634426881847026646522744088785885152076526713863402379555583256254069794474580581723211669152603868461901697108319094892342547589097603947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe648d501d5798f8
  have hBridge52 : q11EdgeS004G001082P01AtanSeries.hi = N3.frac (853964985655102969619224971548619469364404987940479104168776254755995373223543984400734653052889635601659210024975750719082086377717925307823540889504693397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d856da35a1dc4630
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (853964985637937534634426881847026646522744088785885152076526713863402379555583256254069794474580581723211669152603868461901697108319094892342547589097603947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (853964985637937534634426881847026646522744088785885152076526713863402379555583256254069794474580581723211669152603868461901697108319094892342547589097603947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanH0) - ((q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanP6) / (13 : Rat))) = q11EdgeS004G001082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (853964985655102969619224971548619469364404987940479104168776254755995373223543984400734653052889635601659210024975750719082086377717925307823540889504693397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (853964985655102969619224971548619469364404987940479104168776254755995373223543984400734653052889635601659210024975750719082086377717925307823540889504693397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanH0) + ((q11EdgeS004G001082P01AtanDown * q11EdgeS004G001082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G001082P01AtanUp - q11EdgeS004G001082P01AtanDown)) = q11EdgeS004G001082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2e0de080c77c0d97 : q11EdgeS004G001082P01AtanShifted.lo = N3.frac (522383739189714193617049725458332723888945806859753330014112896782201468490427003052918954468514637825478312590466925261765277625456033014904258807019628107006472322439547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00e1bfe664754627 : q11EdgeS004G001082P01AtanShifted.hi = N3.frac (522383739191351217068143900698311451300078180326946489906006168512565268172012609839999031389426950009008649695972858314157186469941265551747101126375697459890986080380549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P01AtanShifted_exact : atanS q11EdgeS004G001082P01AtanReduced = q11EdgeS004G001082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G001082P01AtanReduced q11EdgeS004G001082P01AtanRatio q11EdgeS004G001082P01AtanIndex q11EdgeS004G001082P01AtanSeries q11EdgeS004G001082P01AtanShifted
    q11EdgeS004G001082P01AtanIndex_exact q11EdgeS004G001082P01AtanRatio_exact q11EdgeS004G001082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G001082P01AtanSeries.lo = N3.frac (853964985637937534634426881847026646522744088785885152076526713863402379555583256254069794474580581723211669152603868461901697108319094892342547589097603947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe648d501d5798f8
  have hBridge9 : q11EdgeS004G001082P01AtanSeries.hi = N3.frac (853964985655102969619224971548619469364404987940479104168776254755995373223543984400734653052889635601659210024975750719082086377717925307823540889504693397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d856da35a1dc4630
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (853964985637937534634426881847026646522744088785885152076526713863402379555583256254069794474580581723211669152603868461901697108319094892342547589097603947 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (522383739189714193617049725458332723888945806859753330014112896782201468490427003052918954468514637825478312590466925261765277625456033014904258807019628107006472322439547 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G001082P01AtanSeries.lo) = N3.frac (522383739189714193617049725458332723888945806859753330014112896782201468490427003052918954468514637825478312590466925261765277625456033014904258807019628107006472322439547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (853964985655102969619224971548619469364404987940479104168776254755995373223543984400734653052889635601659210024975750719082086377717925307823540889504693397 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (522383739191351217068143900698311451300078180326946489906006168512565268172012609839999031389426950009008649695972858314157186469941265551747101126375697459890986080380549 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G001082P01AtanSeries.hi) = N3.frac (522383739191351217068143900698311451300078180326946489906006168512565268172012609839999031389426950009008649695972858314157186469941265551747101126375697459890986080380549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G001082P01AtanShifted.lo = N3.frac (522383739189714193617049725458332723888945806859753330014112896782201468490427003052918954468514637825478312590466925261765277625456033014904258807019628107006472322439547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e0de080c77c0d97
  have hBridge21 : q11EdgeS004G001082P01AtanShifted.hi = N3.frac (522383739191351217068143900698311451300078180326946489906006168512565268172012609839999031389426950009008649695972858314157186469941265551747101126375697459890986080380549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00e1bfe664754627
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (522383739189714193617049725458332723888945806859753330014112896782201468490427003052918954468514637825478312590466925261765277625456033014904258807019628107006472322439547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (522383739189714193617049725458332723888945806859753330014112896782201468490427003052918954468514637825478312590466925261765277625456033014904258807019628107006472322439547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G001082P01AtanSeries.lo) = q11EdgeS004G001082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (522383739191351217068143900698311451300078180326946489906006168512565268172012609839999031389426950009008649695972858314157186469941265551747101126375697459890986080380549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (522383739191351217068143900698311451300078180326946489906006168512565268172012609839999031389426950009008649695972858314157186469941265551747101126375697459890986080380549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G001082P01AtanSeries.hi) = q11EdgeS004G001082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G001082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fa801547e68f7061 : q11EdgeS004G001082P01AtanPositive.lo = N3.frac (2304932298218377412078946996257913946274315473717478138742404760036338193032174603613199936835656955201767330040093193249591497057858062500877871038982572088874262910359931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d888638f1ce5f6a : q11EdgeS004G001082P01AtanPositive.hi = N3.frac (2304932298220014435539040797958627641369453226206497421913814550380227984745149056816044805434977993296230095203998806035800647765534575762733542418464948053702574490887813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P01AtanPositive_exact : atanP q11EdgeS004G001082P01AtanMagnitude = q11EdgeS004G001082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G001082P01AtanMagnitude q11EdgeS004G001082P01AtanReduced q11EdgeS004G001082P01AtanShifted q11EdgeS004G001082P01AtanPositive
    q11EdgeS004G001082P01AtanReduced_exact q11EdgeS004G001082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P01AtanMagnitude = N3.frac (4989542261430189517927) (1490167182975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1490167182975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1490167182974999999999 rfl
  have hInt7 : (1 : Int) * 1490167182975000000000 < (4989542261430189517927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3499375078455189517926 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G001082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G001082P01AtanShifted.lo = N3.frac (522383739189714193617049725458332723888945806859753330014112896782201468490427003052918954468514637825478312590466925261765277625456033014904258807019628107006472322439547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e0de080c77c0d97
  have hBridge24 : q11EdgeS004G001082P01AtanShifted.hi = N3.frac (522383739191351217068143900698311451300078180326946489906006168512565268172012609839999031389426950009008649695972858314157186469941265551747101126375697459890986080380549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00e1bfe664754627
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (522383739191351217068143900698311451300078180326946489906006168512565268172012609839999031389426950009008649695972858314157186469941265551747101126375697459890986080380549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2304932298218377412078946996257913946274315473717478138742404760036338193032174603613199936835656955201767330040093193249591497057858062500877871038982572088874262910359931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082P01AtanShifted.hi) = N3.frac (2304932298218377412078946996257913946274315473717478138742404760036338193032174603613199936835656955201767330040093193249591497057858062500877871038982572088874262910359931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (522383739189714193617049725458332723888945806859753330014112896782201468490427003052918954468514637825478312590466925261765277625456033014904258807019628107006472322439547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2304932298220014435539040797958627641369453226206497421913814550380227984745149056816044805434977993296230095203998806035800647765534575762733542418464948053702574490887813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082P01AtanShifted.lo) = N3.frac (2304932298220014435539040797958627641369453226206497421913814550380227984745149056816044805434977993296230095203998806035800647765534575762733542418464948053702574490887813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G001082P01AtanPositive.lo = N3.frac (2304932298218377412078946996257913946274315473717478138742404760036338193032174603613199936835656955201767330040093193249591497057858062500877871038982572088874262910359931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa801547e68f7061
  have hBridge46 : q11EdgeS004G001082P01AtanPositive.hi = N3.frac (2304932298220014435539040797958627641369453226206497421913814550380227984745149056816044805434977993296230095203998806035800647765534575762733542418464948053702574490887813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6d888638f1ce5f6a
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2304932298218377412078946996257913946274315473717478138742404760036338193032174603613199936835656955201767330040093193249591497057858062500877871038982572088874262910359931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2304932298218377412078946996257913946274315473717478138742404760036338193032174603613199936835656955201767330040093193249591497057858062500877871038982572088874262910359931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082P01AtanShifted.hi) = q11EdgeS004G001082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2304932298220014435539040797958627641369453226206497421913814550380227984745149056816044805434977993296230095203998806035800647765534575762733542418464948053702574490887813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2304932298220014435539040797958627641369453226206497421913814550380227984745149056816044805434977993296230095203998806035800647765534575762733542418464948053702574490887813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082P01AtanShifted.lo) = q11EdgeS004G001082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G001082P01AtanValue_exact : atanI q11EdgeS004G001082P01AtanArgument = q11EdgeS004G001082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G001082P01AtanArgument q11EdgeS004G001082P01AtanMagnitude q11EdgeS004G001082P01AtanPositive q11EdgeS004G001082P01AtanValue
    q11EdgeS004G001082P01AtanMagnitude_exact q11EdgeS004G001082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P01AtanArgument = N3.frac (4989542261430189517927) (1490167182975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1490167182975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1490167182974999999999 rfl
  have hInt7 : (0 : Int) * 1490167182975000000000 ≤ (4989542261430189517927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4989542261430189517927 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G001082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082P01AtanPositive.lo = N3.frac (2304932298218377412078946996257913946274315473717478138742404760036338193032174603613199936835656955201767330040093193249591497057858062500877871038982572088874262910359931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa801547e68f7061
  have hBridge10 : q11EdgeS004G001082P01AtanPositive.hi = N3.frac (2304932298220014435539040797958627641369453226206497421913814550380227984745149056816044805434977993296230095203998806035800647765534575762733542418464948053702574490887813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6d888638f1ce5f6a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1408002806663 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2304932298218377412078946996257913946274315473717478138742404760036338193032174603613199936835656955201767330040093193249591497057858062500877871038982572088874262910359931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 877680099197624811508121163824364024193299290982517802069980959846283507247021316697413925231647949435744083076717309196614972913426971498101156257117351962030907857043456 rfl
  have hInt13 : (2304932298218377412078946996257913946274315473717478138742404760036338193032174603613199936835656955201767330040093193249591497057858062500877871038982572088874262910359931 : Int) * 1099511627776 < ((1408002806663 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 922245192949368725292954640540860631710004431722680604207788323306674828434723865489071686448287997327704289561538835805950839111834350890658408260258648037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G001082P01AtanPositive.lo) = N3.frac (1408002806663) 1099511627776 := root129_rdn_cert (1408002806663 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1408002806665 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2304932298220014435539040797958627641369453226206497421913814550380227984745149056816044805434977993296230095203998806035800647765534575762733542418464948053702574490887813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 877681136365866960306917434449796790441783173926781601545363378575461591328774322159232037196572180260183466626043143177954596275146217941344197132136742237953751030693887 rfl
  have hInt17 : (2304932298220014435539040797958627641369453226206497421913814550380227984745149056816044805434977993296230095203998806035800647765534575762733542418464948053702574490887813 : Int) * 1099511627776 ≤ (1408002806665 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 922244155781126576494158369915427865461520548778416804732405904577496744352970860027253574483363766503264906012213001824611215750115104447415367385239257762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G001082P01AtanPositive.hi) = N3.frac (1408002806665) 1099511627776 := root129_rup_cert (1408002806665 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G001082P01AtanValue.lo = N3.frac (1408002806663) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G001082P01AtanValue.hi = N3.frac (1408002806665) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1408002806663 : Int) * 1099511627776 = (1408002806663 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G001082P01AtanPositive.lo) = q11EdgeS004G001082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1408002806665 : Int) * 1099511627776 = (1408002806665 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G001082P01AtanPositive.hi) = q11EdgeS004G001082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G001082P01 : EV := ⟨⟨((52069604577 : Rat) / 549755813888), ((52069604579 : Rat) / 549755813888)⟩, ⟨((367357060163 : Rat) / 549755813888), ((734714120327 : Rat) / 1099511627776)⟩, ⟨((1408002806663 : Rat) / 1099511627776), ((1408002806665 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G001082P01AtU_exact : edge q11EdgeS004G001082P01U q11EdgeS004G001082Y = q11EdgeS004G001082P01 := by
  refine q11Edge082_exact q11EdgeS004G001082P01U q11EdgeS004G001082Y q11EdgeS004G001082P01LogArgument q11EdgeS004G001082P01AtanArgument q11EdgeS004G001082P01LogValue q11EdgeS004G001082P01AtanValue q11EdgeS004G001082P01
    q11EdgeS004G001082P01LogArgument_exact q11EdgeS004G001082P01AtanArgument_exact q11EdgeS004G001082P01LogValue_exact q11EdgeS004G001082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P01U = N3.frac (4989542261430189517927) (2669378786309616302500) := rfl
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
  have hInt17 : 0 < (2669378786309616302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2669378786309616302499 rfl
  have hInt18 : (0 : Int) * 2669378786309616302500 ≤ (4989542261430189517927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4989542261430189517927 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G001082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1067751514523846521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067751514523846520 rfl
  have hInt22 : (0 : Int) * 1067751514523846521 ≤ (596066873190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 596066873190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G001082P01LogValue.lo = N3.frac (367357060163) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G001082P01LogValue.hi = N3.frac (734714120327) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (367357060163 : Int) * (549755813888 : Int) = (367357060163 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P01LogValue.lo) = N3.frac (367357060163) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (734714120327 : Int) * (1099511627776 : Int) = (734714120327 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P01LogValue.hi) = N3.frac (734714120327) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G001082P01AtanValue.lo = N3.frac (1408002806663) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G001082P01AtanValue.hi = N3.frac (1408002806665) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((367357060163 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182398753725 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P01LogValue.lo) - (1 : Rat)) = N3.frac (-182398753725) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2669378786309616302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (58700260289720189693675228364800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4989542261430189517927 : Int) * (-182398753725 : Int) * (58700260289720189693675228364800 : Int) = (-36403451605723388166417733821123 : Int) * 2669378786309616302500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P01LogValue.lo) - (1 : Rat))) = N3.frac (-36403451605723388166417733821123) (58700260289720189693675228364800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (596066873190000000 : Int) * (1408002806663 : Int) * (9171915670268779639636754432 : Int) = (6556748675080925844257578125 : Int) * 1067751514523846521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G001082Y * q11EdgeS004G001082P01AtanValue.lo) = N3.frac (6556748675080925844257578125) (9171915670268779639636754432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (58700260289720189693675228364800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (58700260289720189693675228364800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-36403451605723388166417733821123 : Int) * 9171915670268779639636754432 + (6556748675080925844257578125 : Int) * 58700260289720189693675228364800) * (58700260289720189693675228364800 : Int) = (5559739914794537236830766178877 : Int) * 58700260289720189693675228364800 * 9171915670268779639636754432 := rfl
  have hBridge57 : ((q11EdgeS004G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P01AtanValue.lo)) = N3.frac (5559739914794537236830766178877) (58700260289720189693675228364800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((734714120327 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364797507449 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P01LogValue.hi) - (1 : Rat)) = N3.frac (-364797507449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2669378786309616302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2935013014486009484683761418240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4989542261430189517927 : Int) * (-364797507449 : Int) * (2935013014486009484683761418240000 : Int) = (-1820172580281179866059456501538223 : Int) * 2669378786309616302500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1820172580281179866059456501538223) (2935013014486009484683761418240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (596066873190000000 : Int) * (1408002806665 : Int) * (9171915670268779639636754432 : Int) = (6556748675090239389151171875 : Int) * 1067751514523846521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G001082Y * q11EdgeS004G001082P01AtanValue.hi) = N3.frac (6556748675090239389151171875) (9171915670268779639636754432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2935013014486009484683761418240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2935013014486009484683761418240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1820172580281179866059456501538223 : Int) * 9171915670268779639636754432 + (6556748675090239389151171875 : Int) * 2935013014486009484683761418240000) * (2935013014486009484683761418240000 : Int) = (277986995747696738468918498461777 : Int) * 2935013014486009484683761418240000 * 9171915670268779639636754432 := rfl
  have hBridge77 : ((q11EdgeS004G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P01AtanValue.hi)) = N3.frac (277986995747696738468918498461777) (2935013014486009484683761418240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (58700260289720189693675228364800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (104139209154 : Int) * 58700260289720189693675228364800 ≤ (5559739914794537236830766178877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21529711214241143143677246308352 rfl
  have hInt80 : (5559739914794537236830766178877 : Int) * 1099511627776 < ((104139209154 : Int)+1) * 58700260289720189693675228364800 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37170549075479046549997982056447 rfl
  have hBridge81 : (rdn ((q11EdgeS004G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P01AtanValue.lo))) = N3.frac (104139209154) 1099511627776 := root129_rdn_cert (104139209154 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2935013014486009484683761418240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((104139209158 : Int)-1) * 2935013014486009484683761418240000 < (277986995747696738468918498461777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034418540998717890403866563837951 rfl
  have hInt84 : (277986995747696738468918498461777 : Int) * 1099511627776 ≤ (104139209158 : Int) * 2935013014486009484683761418240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1900594473487291594279894854402048 rfl
  have hBridge85 : (rup ((q11EdgeS004G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P01AtanValue.hi))) = N3.frac (104139209158) 1099511627776 := root129_rup_cert (104139209158 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G001082P01.g.lo = N3.frac (52069604577) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (104139209154 : Int) * 549755813888 = (52069604577 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P01AtanValue.lo))) = q11EdgeS004G001082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G001082P01.g.hi = N3.frac (52069604579) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (104139209158 : Int) * 549755813888 = (52069604579 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P01AtanValue.hi))) = q11EdgeS004G001082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G001082P01.l.lo = N3.frac (367357060163) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (367357060163 : Int) * 549755813888 = (367357060163 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P01LogValue.lo) = q11EdgeS004G001082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G001082P01.l.hi = N3.frac (734714120327) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (734714120327 : Int) * 1099511627776 = (734714120327 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P01LogValue.hi) = q11EdgeS004G001082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G001082P01.a.lo = N3.frac (1408002806663) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1408002806663 : Int) * 1099511627776 = (1408002806663 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G001082P01AtanValue.lo = q11EdgeS004G001082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G001082P01.a.hi = N3.frac (1408002806665) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1408002806665 : Int) * 1099511627776 = (1408002806665 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G001082P01AtanValue.hi = q11EdgeS004G001082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G001082P01_exact : edge (q11EdgeS004G001082X - pinnedEdge 1) q11EdgeS004G001082Y = q11EdgeS004G001082P01 := by
  rw [q11EdgeS004G001082P01U_exact]
  exact q11EdgeS004G001082P01AtU_exact

end Li2Lean.P0.Q11Data
end
