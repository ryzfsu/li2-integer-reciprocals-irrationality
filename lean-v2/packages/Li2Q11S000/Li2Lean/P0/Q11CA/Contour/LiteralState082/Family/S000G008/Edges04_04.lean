/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G008.Coordinates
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
def q11EdgeS000G008082P04U : Rat := ((8281808689389420276379 : Rat) / 5000212520118395605000)
def q11EdgeS000G008082P04LogArgument : Rat := ((68593927551410499139230915465917096745351641 : Rat) / 25002125246348756772881966719283316025000000)
def q11EdgeS000G008082P04AtanArgument : Rat := ((8281808689389420276379 : Rat) / 74648400950000000000)
theorem q11EdgeS000G008082P04U_exact : q11EdgeS000G008082X - pinnedEdge 4 = q11EdgeS000G008082P04U := by
  have hBridge1 : q11EdgeS000G008082X = N3.frac (12031968079478216980129) (5000212520118395605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031968079478216980129 : Int) * 32 - (24 : Int) * 5000212520118395605000) * (5000212520118395605000 : Int) = (8281808689389420276379 : Int) * 5000212520118395605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G008082X - pinnedEdge 4) = N3.frac (8281808689389420276379) (5000212520118395605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G008082P04U = N3.frac (8281808689389420276379) (5000212520118395605000) := rfl
  have hInt9 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8281808689389420276379 : Int) * 5000212520118395605000 = (8281808689389420276379 : Int) * 5000212520118395605000 := rfl
  have hBridge12 : (q11EdgeS000G008082X - pinnedEdge 4) = q11EdgeS000G008082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G008082P04LogArgument_exact : q11EdgeS000G008082P04U ^ 2 + q11EdgeS000G008082Y ^ 2 = q11EdgeS000G008082P04LogArgument := by
  have hBridge1 : q11EdgeS000G008082P04U = N3.frac (8281808689389420276379) (5000212520118395605000) := rfl
  have hInt2 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8281808689389420276379 : Int) * (8281808689389420276379 : Int) * (25002125246348756772881966719283316025000000 : Int) = (68588355167646107178328415465917096745351641 : Int) * 5000212520118395605000 * 5000212520118395605000 := rfl
  have hBridge6 : (q11EdgeS000G008082P04U * q11EdgeS000G008082P04U) = N3.frac (68588355167646107178328415465917096745351641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P04U ^ 2) = (q11EdgeS000G008082P04U * q11EdgeS000G008082P04U) := pow_two q11EdgeS000G008082P04U
  have hBridge8 : (q11EdgeS000G008082P04U ^ 2) = N3.frac (68588355167646107178328415465917096745351641) (25002125246348756772881966719283316025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt10 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14929680190000000 : Int) * (14929680190000000 : Int) * (1000085009853950270915278668771332641 : Int) = (222895350575678436100000000000000 : Int) * 1000042504023679121 * 1000042504023679121 := rfl
  have hBridge14 : (q11EdgeS000G008082Y * q11EdgeS000G008082Y) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G008082Y ^ 2) = (q11EdgeS000G008082Y * q11EdgeS000G008082Y) := pow_two q11EdgeS000G008082Y
  have hBridge16 : (q11EdgeS000G008082Y ^ 2) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := hBridge15.trans hBridge14
  have hInt17 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((68588355167646107178328415465917096745351641 : Int) * 1000085009853950270915278668771332641 + (222895350575678436100000000000000 : Int) * 25002125246348756772881966719283316025000000) * (25002125246348756772881966719283316025000000 : Int) = (68593927551410499139230915465917096745351641 : Int) * 25002125246348756772881966719283316025000000 * 1000085009853950270915278668771332641 := rfl
  have hBridge21 : ((q11EdgeS000G008082P04U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = N3.frac (68593927551410499139230915465917096745351641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G008082P04LogArgument = N3.frac (68593927551410499139230915465917096745351641) (25002125246348756772881966719283316025000000) := rfl
  have hInt23 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68593927551410499139230915465917096745351641 : Int) * 25002125246348756772881966719283316025000000 = (68593927551410499139230915465917096745351641 : Int) * 25002125246348756772881966719283316025000000 := rfl
  have hBridge26 : ((q11EdgeS000G008082P04U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = q11EdgeS000G008082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G008082P04AtanArgument_exact : q11EdgeS000G008082P04U / q11EdgeS000G008082Y = q11EdgeS000G008082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G008082P04U = N3.frac (8281808689389420276379) (5000212520118395605000) := rfl
  have hBridge2 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14929680190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8281808689389420276379 : Int) * 1000042504023679121 * (74648400950000000000 : Int) = (8281808689389420276379 : Int) * 5000212520118395605000 * (14929680190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G008082P04U / q11EdgeS000G008082Y) = N3.frac (8281808689389420276379) (74648400950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G008082P04AtanArgument = N3.frac (8281808689389420276379) (74648400950000000000) := rfl
  have hInt10 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8281808689389420276379 : Int) * 74648400950000000000 = (8281808689389420276379 : Int) * 74648400950000000000 := rfl
  have hBridge13 : (q11EdgeS000G008082P04U / q11EdgeS000G008082Y) = q11EdgeS000G008082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G008082P04LogK : Int := 2
def q11EdgeS000G008082P04LogDown : Rat := ((377067050273 : Rat) / 549755813888)
def q11EdgeS000G008082P04LogUp : Rat := ((754134100547 : Rat) / 1099511627776)
def q11EdgeS000G008082P04LogY : Rat := ((-172688763615 : Rat) / 926822864161)
theorem q11EdgeS000G008082P04LogK_exact : logRed q11EdgeS000G008082P04LogArgument = q11EdgeS000G008082P04LogK := by
  have hBridge1 : q11EdgeS000G008082P04LogArgument = N3.frac (68593927551410499139230915465917096745351641) (25002125246348756772881966719283316025000000) := rfl
  have hInt2 : (25002125246348756772881966719283316025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5595172225821065560660072336917931401153961 : Int) * 68593927551410499139230915465917096745351641 + (-15350488589032356896689953128314428874312405 : Int) * 25002125246348756772881966719283316025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G008082P04LogArgument.num = (68593927551410499139230915465917096745351641 : Int) ∧ q11EdgeS000G008082P04LogArgument.den = (25002125246348756772881966719283316025000000 : Nat) := N3.canonical hInt2 (5595172225821065560660072336917931401153961) (-15350488589032356896689953128314428874312405) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68593927551410499139230915465917096745351641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68593927551410499139230915465917096745351641 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68593927551410499139230915465917096745351641 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25002125246348756772881966719283316025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25002125246348756772881966719283316025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25002125246348756772881966719283316025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50004250492697513545763933438566632050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68593927551410499139230915465917096745351641 : Int) * 1 * (50004250492697513545763933438566632050000000 : Int) = (68593927551410499139230915465917096745351641 : Int) * 25002125246348756772881966719283316025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G008082P04LogArgument / pow2z (1 : Int)) = N3.frac (68593927551410499139230915465917096745351641) (50004250492697513545763933438566632050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50004250492697513545763933438566632050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50004250492697513545763933438566632049999999 rfl
  have hInt41 : (4 : Int) * 50004250492697513545763933438566632050000000 < (68593927551410499139230915465917096745351641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5764780683441443234637012643484762036054922 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G008082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G008082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G008082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68593927551410499139230915465917096745351641 : Int) - (Nat.log2 25002125246348756772881966719283316025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G008082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G008082P04LogDown_exact : rdn (q11EdgeS000G008082P04LogArgument / pow2z q11EdgeS000G008082P04LogK) = q11EdgeS000G008082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G008082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G008082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P04LogArgument = N3.frac (68593927551410499139230915465917096745351641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100008500985395027091527866877133264100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68593927551410499139230915465917096745351641 : Int) * 1 * (100008500985395027091527866877133264100000000 : Int) = (68593927551410499139230915465917096745351641 : Int) * 25002125246348756772881966719283316025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P04LogArgument / pow2z q11EdgeS000G008082P04LogK) = N3.frac (68593927551410499139230915465917096745351641) (100008500985395027091527866877133264100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100008500985395027091527866877133264100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (754134100546 : Int) * 100008500985395027091527866877133264100000000 ≤ (68593927551410499139230915465917096745351641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25738395181760420392240474119082358822780416 rfl
  have hInt18 : (68593927551410499139230915465917096745351641 : Int) * 1099511627776 < ((754134100546 : Int)+1) * 100008500985395027091527866877133264100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74270105803634606699287392758050905277219583 rfl
  have hBridge19 : (rdn (q11EdgeS000G008082P04LogArgument / pow2z q11EdgeS000G008082P04LogK)) = N3.frac (754134100546) 1099511627776 := root129_rdn_cert (754134100546 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082P04LogDown = N3.frac (377067050273) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754134100546 : Int) * 549755813888 = (377067050273 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G008082P04LogArgument / pow2z q11EdgeS000G008082P04LogK)) = q11EdgeS000G008082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082P04LogUp_exact : rup (q11EdgeS000G008082P04LogArgument / pow2z q11EdgeS000G008082P04LogK) = q11EdgeS000G008082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G008082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G008082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P04LogArgument = N3.frac (68593927551410499139230915465917096745351641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100008500985395027091527866877133264100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68593927551410499139230915465917096745351641 : Int) * 1 * (100008500985395027091527866877133264100000000 : Int) = (68593927551410499139230915465917096745351641 : Int) * 25002125246348756772881966719283316025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P04LogArgument / pow2z q11EdgeS000G008082P04LogK) = N3.frac (68593927551410499139230915465917096745351641) (100008500985395027091527866877133264100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100008500985395027091527866877133264100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((754134100547 : Int)-1) * 100008500985395027091527866877133264100000000 < (68593927551410499139230915465917096745351641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25738395181760420392240474119082358822780415 rfl
  have hInt18 : (68593927551410499139230915465917096745351641 : Int) * 1099511627776 ≤ (754134100547 : Int) * 100008500985395027091527866877133264100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74270105803634606699287392758050905277219584 rfl
  have hBridge19 : (rup (q11EdgeS000G008082P04LogArgument / pow2z q11EdgeS000G008082P04LogK)) = N3.frac (754134100547) 1099511627776 := root129_rup_cert (754134100547 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082P04LogUp = N3.frac (754134100547) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754134100547 : Int) * 1099511627776 = (754134100547 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G008082P04LogArgument / pow2z q11EdgeS000G008082P04LogK)) = q11EdgeS000G008082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082P04LogY_exact : logCoordinate q11EdgeS000G008082P04LogDown = q11EdgeS000G008082P04LogY := by
  have hBridge1 : q11EdgeS000G008082P04LogDown = N3.frac (377067050273) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((377067050273 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-172688763615 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G008082P04LogDown - (1 : Rat)) = N3.frac (-172688763615) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((377067050273 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (926822864161 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G008082P04LogDown + (1 : Rat)) = N3.frac (926822864161) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-172688763615 : Int) * 549755813888 * (926822864161 : Int) = (-172688763615 : Int) * 549755813888 * (926822864161 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G008082P04LogDown - (1 : Rat)) / (q11EdgeS000G008082P04LogDown + (1 : Rat))) = N3.frac (-172688763615) (926822864161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G008082P04LogDown = ((q11EdgeS000G008082P04LogDown - (1 : Rat)) / (q11EdgeS000G008082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G008082P04LogDown = N3.frac (-172688763615) (926822864161) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G008082P04LogY = N3.frac (-172688763615) (926822864161) := rfl
  have hInt23 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-172688763615 : Int) * 926822864161 = (-172688763615 : Int) * 926822864161 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G008082P04LogDown = q11EdgeS000G008082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G008082P04LogH0 : Rat := ((36438549784541919232488846580467456899587062235479894668810391145222928179751753251446819305003526739256025024822772081052 : Rat) / 36012901693401889983695480681725178489678447195526932833094216914822648808784195078145075276566211093336357416850913947277)
def q11EdgeS000G008082P04LogH1 : Rat := ((42819716199277575922419061210607738352007748574269530507266848322186982228955202593489344422168557 : Rat) / 125772557518727389270928471926746971479038752363842308638237453245345024642143635669235065245044711)
def q11EdgeS000G008082P04LogH2 : Rat := ((50049633655981294067415472770365305750986098365487922863327997687456459872 : Rat) / 244028844617276918739526756498527744477785527433852452504409686306935249985)
def q11EdgeS000G008082P04LogH3 : Rat := ((8342092281661807094780502424418153000578374112951 : Rat) / 56816919219958911149675106916384984461695337636557)
def q11EdgeS000G008082P04LogH4 : Rat := ((9717399518557490171387156 : Rat) / 85041061531628346365158179)
def q11EdgeS000G008082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082P04LogP1 : Rat := ((29821409078877347868225 : Rat) / 859000621531599458233921)
def q11EdgeS000G008082P04LogP2 : Rat := ((889316439449748309448867664774978951964650625 : Rat) / 737882067791674170775001388524480317684355034241)
def q11EdgeS000G008082P04LogP3 : Rat := ((26520669341401601442542299326448979815708019791298804651400663890625 : Rat) / 633841154850069918803965601294877258383858512815201175336129055342688961)
def q11EdgeS000G008082P04LogP4 : Rat := ((790883729475577851212947630291974463318443774202179322974760499228008260818539578312890625 : Rat) / 544469945968516836670686025656913296446055205038278392373322308421407033082872881685000282446081)
def q11EdgeS000G008082P04LogP5 : Rat := ((23585267230519373665526765598089380884904046402544027774164221995715017430510617697244163901386698781881337890625 : Rat) / 467700021992232337450590658204223097268551262279570556273950869023670763750444091923962016578781962251121524894167713601)
def q11EdgeS000G008082P04LogP6 : Rat := ((703345902315958852410227145403852874545640188000140341354093546670191269802163794399261772461238321498651790987923542147000761962890625 : Rat) / 401754609581670313353402579857478461666236807245318186061831574626513055346946992401532672274934018650124572143554943179026808357159433991259521)
theorem q11EdgeS000G008082P04LogH6_exact : hsum (q11EdgeS000G008082P04LogY ^ 2) 6 0 = q11EdgeS000G008082P04LogH6 := by
  have hBridge1 : q11EdgeS000G008082P04LogY = N3.frac (-172688763615) (926822864161) := rfl
  have hInt2 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172688763615 : Int) * (-172688763615 : Int) * (859000621531599458233921 : Int) = (29821409078877347868225 : Int) * 926822864161 * 926822864161 := rfl
  have hBridge6 : (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) = N3.frac (29821409078877347868225) (859000621531599458233921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P04LogY ^ 2) = (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) := pow_two q11EdgeS000G008082P04LogY
  have hBridge8 : (q11EdgeS000G008082P04LogY ^ 2) = N3.frac (29821409078877347868225) (859000621531599458233921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G008082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G008082P04LogH5_exact : hsum (q11EdgeS000G008082P04LogY ^ 2) 5 1 = q11EdgeS000G008082P04LogH5 := by
  have hBridge1 : q11EdgeS000G008082P04LogY = N3.frac (-172688763615) (926822864161) := rfl
  have hInt2 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172688763615 : Int) * (-172688763615 : Int) * (859000621531599458233921 : Int) = (29821409078877347868225 : Int) * 926822864161 * 926822864161 := rfl
  have hBridge6 : (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) = N3.frac (29821409078877347868225) (859000621531599458233921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P04LogY ^ 2) = (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) := pow_two q11EdgeS000G008082P04LogY
  have hBridge8 : (q11EdgeS000G008082P04LogY ^ 2) = N3.frac (29821409078877347868225) (859000621531599458233921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29821409078877347868225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 859000621531599458233921 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G008082P04LogY ^ 2) * q11EdgeS000G008082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082P04LogY ^ 2) * q11EdgeS000G008082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082P04LogY ^ 2) * q11EdgeS000G008082P04LogH6)) = q11EdgeS000G008082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P04LogY ^ 2) 5 0 q11EdgeS000G008082P04LogH6 q11EdgeS000G008082P04LogH5 q11EdgeS000G008082P04LogH6_exact hBridge32
theorem q11EdgeS000G008082P04LogH4_exact : hsum (q11EdgeS000G008082P04LogY ^ 2) 4 2 = q11EdgeS000G008082P04LogH4 := by
  have hBridge1 : q11EdgeS000G008082P04LogY = N3.frac (-172688763615) (926822864161) := rfl
  have hInt2 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172688763615 : Int) * (-172688763615 : Int) * (859000621531599458233921 : Int) = (29821409078877347868225 : Int) * 926822864161 * 926822864161 := rfl
  have hBridge6 : (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) = N3.frac (29821409078877347868225) (859000621531599458233921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P04LogY ^ 2) = (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) := pow_two q11EdgeS000G008082P04LogY
  have hBridge8 : (q11EdgeS000G008082P04LogY ^ 2) = N3.frac (29821409078877347868225) (859000621531599458233921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P04LogH4 = N3.frac (9717399518557490171387156) (85041061531628346365158179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9449006836847594040573131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29821409078877347868225 : Int) * (1 : Int) * (9449006836847594040573131 : Int) = (29821409078877347868225 : Int) * 859000621531599458233921 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G008082P04LogY ^ 2) * q11EdgeS000G008082P04LogH5) = N3.frac (29821409078877347868225) (9449006836847594040573131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9449006836847594040573131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85041061531628346365158179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9449006836847594040573131 + (29821409078877347868225 : Int) * 9) * (85041061531628346365158179 : Int) = (9717399518557490171387156 : Int) * 9 * 9449006836847594040573131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082P04LogY ^ 2) * q11EdgeS000G008082P04LogH5)) = N3.frac (9717399518557490171387156) (85041061531628346365158179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85041061531628346365158179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85041061531628346365158179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9717399518557490171387156 : Int) * 85041061531628346365158179 = (9717399518557490171387156 : Int) * 85041061531628346365158179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082P04LogY ^ 2) * q11EdgeS000G008082P04LogH5)) = q11EdgeS000G008082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P04LogY ^ 2) 4 1 q11EdgeS000G008082P04LogH5 q11EdgeS000G008082P04LogH4 q11EdgeS000G008082P04LogH5_exact hBridge32
theorem q11EdgeS000G008082P04LogH3_exact : hsum (q11EdgeS000G008082P04LogY ^ 2) 3 3 = q11EdgeS000G008082P04LogH3 := by
  have hBridge1 : q11EdgeS000G008082P04LogY = N3.frac (-172688763615) (926822864161) := rfl
  have hInt2 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172688763615 : Int) * (-172688763615 : Int) * (859000621531599458233921 : Int) = (29821409078877347868225 : Int) * 926822864161 * 926822864161 := rfl
  have hBridge6 : (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) = N3.frac (29821409078877347868225) (859000621531599458233921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P04LogY ^ 2) = (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) := pow_two q11EdgeS000G008082P04LogY
  have hBridge8 : (q11EdgeS000G008082P04LogY ^ 2) = N3.frac (29821409078877347868225) (859000621531599458233921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P04LogH3 = N3.frac (8342092281661807094780502424418153000578374112951) (56816919219958911149675106916384984461695337636557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P04LogH4 = N3.frac (9717399518557490171387156) (85041061531628346365158179) := rfl
  have hInt19 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85041061531628346365158179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8116702745708415878525015273769283494527905376651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29821409078877347868225 : Int) * (9717399518557490171387156 : Int) * (8116702745708415878525015273769283494527905376651 : Int) = (32198505136198745179355307235552786578638390900 : Int) * 859000621531599458233921 * 85041061531628346365158179 := rfl
  have hBridge23 : ((q11EdgeS000G008082P04LogY ^ 2) * q11EdgeS000G008082P04LogH4) = N3.frac (32198505136198745179355307235552786578638390900) (8116702745708415878525015273769283494527905376651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8116702745708415878525015273769283494527905376651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56816919219958911149675106916384984461695337636557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8116702745708415878525015273769283494527905376651 + (32198505136198745179355307235552786578638390900 : Int) * 7) * (56816919219958911149675106916384984461695337636557 : Int) = (8342092281661807094780502424418153000578374112951 : Int) * 7 * 8116702745708415878525015273769283494527905376651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082P04LogY ^ 2) * q11EdgeS000G008082P04LogH4)) = N3.frac (8342092281661807094780502424418153000578374112951) (56816919219958911149675106916384984461695337636557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56816919219958911149675106916384984461695337636557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56816919219958911149675106916384984461695337636557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8342092281661807094780502424418153000578374112951 : Int) * 56816919219958911149675106916384984461695337636557 = (8342092281661807094780502424418153000578374112951 : Int) * 56816919219958911149675106916384984461695337636557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082P04LogY ^ 2) * q11EdgeS000G008082P04LogH4)) = q11EdgeS000G008082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P04LogY ^ 2) 3 2 q11EdgeS000G008082P04LogH4 q11EdgeS000G008082P04LogH3 q11EdgeS000G008082P04LogH4_exact hBridge32
theorem q11EdgeS000G008082P04LogH2_exact : hsum (q11EdgeS000G008082P04LogY ^ 2) 2 4 = q11EdgeS000G008082P04LogH2 := by
  have hBridge1 : q11EdgeS000G008082P04LogY = N3.frac (-172688763615) (926822864161) := rfl
  have hInt2 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172688763615 : Int) * (-172688763615 : Int) * (859000621531599458233921 : Int) = (29821409078877347868225 : Int) * 926822864161 * 926822864161 := rfl
  have hBridge6 : (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) = N3.frac (29821409078877347868225) (859000621531599458233921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P04LogY ^ 2) = (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) := pow_two q11EdgeS000G008082P04LogY
  have hBridge8 : (q11EdgeS000G008082P04LogY ^ 2) = N3.frac (29821409078877347868225) (859000621531599458233921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P04LogH2 = N3.frac (50049633655981294067415472770365305750986098365487922863327997687456459872) (244028844617276918739526756498527744477785527433852452504409686306935249985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P04LogH3 = N3.frac (8342092281661807094780502424418153000578374112951) (56816919219958911149675106916384984461695337636557) := rfl
  have hInt19 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56816919219958911149675106916384984461695337636557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48805768923455383747905351299705548895557105486770490500881937261387049997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29821409078877347868225 : Int) * (8342092281661807094780502424418153000578374112951 : Int) * (48805768923455383747905351299705548895557105486770490500881937261387049997 : Int) = (248772946505182063902024294131951371085798575743486472489212085213881975 : Int) * 859000621531599458233921 * 56816919219958911149675106916384984461695337636557 := rfl
  have hBridge23 : ((q11EdgeS000G008082P04LogY ^ 2) * q11EdgeS000G008082P04LogH3) = N3.frac (248772946505182063902024294131951371085798575743486472489212085213881975) (48805768923455383747905351299705548895557105486770490500881937261387049997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48805768923455383747905351299705548895557105486770490500881937261387049997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (244028844617276918739526756498527744477785527433852452504409686306935249985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48805768923455383747905351299705548895557105486770490500881937261387049997 + (248772946505182063902024294131951371085798575743486472489212085213881975 : Int) * 5) * (244028844617276918739526756498527744477785527433852452504409686306935249985 : Int) = (50049633655981294067415472770365305750986098365487922863327997687456459872 : Int) * 5 * 48805768923455383747905351299705548895557105486770490500881937261387049997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082P04LogY ^ 2) * q11EdgeS000G008082P04LogH3)) = N3.frac (50049633655981294067415472770365305750986098365487922863327997687456459872) (244028844617276918739526756498527744477785527433852452504409686306935249985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (244028844617276918739526756498527744477785527433852452504409686306935249985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (244028844617276918739526756498527744477785527433852452504409686306935249985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50049633655981294067415472770365305750986098365487922863327997687456459872 : Int) * 244028844617276918739526756498527744477785527433852452504409686306935249985 = (50049633655981294067415472770365305750986098365487922863327997687456459872 : Int) * 244028844617276918739526756498527744477785527433852452504409686306935249985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082P04LogY ^ 2) * q11EdgeS000G008082P04LogH3)) = q11EdgeS000G008082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P04LogY ^ 2) 2 3 q11EdgeS000G008082P04LogH3 q11EdgeS000G008082P04LogH2 q11EdgeS000G008082P04LogH3_exact hBridge32
theorem q11EdgeS000G008082P04LogH1_exact : hsum (q11EdgeS000G008082P04LogY ^ 2) 1 5 = q11EdgeS000G008082P04LogH1 := by
  have hBridge1 : q11EdgeS000G008082P04LogY = N3.frac (-172688763615) (926822864161) := rfl
  have hInt2 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172688763615 : Int) * (-172688763615 : Int) * (859000621531599458233921 : Int) = (29821409078877347868225 : Int) * 926822864161 * 926822864161 := rfl
  have hBridge6 : (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) = N3.frac (29821409078877347868225) (859000621531599458233921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P04LogY ^ 2) = (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) := pow_two q11EdgeS000G008082P04LogY
  have hBridge8 : (q11EdgeS000G008082P04LogY ^ 2) = N3.frac (29821409078877347868225) (859000621531599458233921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P04LogH1 = N3.frac (42819716199277575922419061210607738352007748574269530507266848322186982228955202593489344422168557) (125772557518727389270928471926746971479038752363842308638237453245345024642143635669235065245044711) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P04LogH2 = N3.frac (50049633655981294067415472770365305750986098365487922863327997687456459872) (244028844617276918739526756498527744477785527433852452504409686306935249985) := rfl
  have hInt19 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (244028844617276918739526756498527744477785527433852452504409686306935249985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41924185839575796423642823975582323826346250787947436212745817748448341547381211889745021748348237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29821409078877347868225 : Int) * (50049633655981294067415472770365305750986098365487922863327997687456459872 : Int) * (41924185839575796423642823975582323826346250787947436212745817748448341547381211889745021748348237 : Int) = (298510119900593166258745745008471508553832595440698098173676857912880227191330234581440891273440 : Int) * 859000621531599458233921 * 244028844617276918739526756498527744477785527433852452504409686306935249985 := rfl
  have hBridge23 : ((q11EdgeS000G008082P04LogY ^ 2) * q11EdgeS000G008082P04LogH2) = N3.frac (298510119900593166258745745008471508553832595440698098173676857912880227191330234581440891273440) (41924185839575796423642823975582323826346250787947436212745817748448341547381211889745021748348237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41924185839575796423642823975582323826346250787947436212745817748448341547381211889745021748348237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125772557518727389270928471926746971479038752363842308638237453245345024642143635669235065245044711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41924185839575796423642823975582323826346250787947436212745817748448341547381211889745021748348237 + (298510119900593166258745745008471508553832595440698098173676857912880227191330234581440891273440 : Int) * 3) * (125772557518727389270928471926746971479038752363842308638237453245345024642143635669235065245044711 : Int) = (42819716199277575922419061210607738352007748574269530507266848322186982228955202593489344422168557 : Int) * 3 * 41924185839575796423642823975582323826346250787947436212745817748448341547381211889745021748348237 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082P04LogY ^ 2) * q11EdgeS000G008082P04LogH2)) = N3.frac (42819716199277575922419061210607738352007748574269530507266848322186982228955202593489344422168557) (125772557518727389270928471926746971479038752363842308638237453245345024642143635669235065245044711) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125772557518727389270928471926746971479038752363842308638237453245345024642143635669235065245044711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125772557518727389270928471926746971479038752363842308638237453245345024642143635669235065245044711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42819716199277575922419061210607738352007748574269530507266848322186982228955202593489344422168557 : Int) * 125772557518727389270928471926746971479038752363842308638237453245345024642143635669235065245044711 = (42819716199277575922419061210607738352007748574269530507266848322186982228955202593489344422168557 : Int) * 125772557518727389270928471926746971479038752363842308638237453245345024642143635669235065245044711 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082P04LogY ^ 2) * q11EdgeS000G008082P04LogH2)) = q11EdgeS000G008082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P04LogY ^ 2) 1 4 q11EdgeS000G008082P04LogH2 q11EdgeS000G008082P04LogH1 q11EdgeS000G008082P04LogH2_exact hBridge32
theorem q11EdgeS000G008082P04LogH0_exact : hsum (q11EdgeS000G008082P04LogY ^ 2) 0 6 = q11EdgeS000G008082P04LogH0 := by
  have hBridge1 : q11EdgeS000G008082P04LogY = N3.frac (-172688763615) (926822864161) := rfl
  have hInt2 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172688763615 : Int) * (-172688763615 : Int) * (859000621531599458233921 : Int) = (29821409078877347868225 : Int) * 926822864161 * 926822864161 := rfl
  have hBridge6 : (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) = N3.frac (29821409078877347868225) (859000621531599458233921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P04LogY ^ 2) = (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) := pow_two q11EdgeS000G008082P04LogY
  have hBridge8 : (q11EdgeS000G008082P04LogY ^ 2) = N3.frac (29821409078877347868225) (859000621531599458233921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P04LogH0 = N3.frac (36438549784541919232488846580467456899587062235479894668810391145222928179751753251446819305003526739256025024822772081052) (36012901693401889983695480681725178489678447195526932833094216914822648808784195078145075276566211093336357416850913947277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P04LogH1 = N3.frac (42819716199277575922419061210607738352007748574269530507266848322186982228955202593489344422168557) (125772557518727389270928471926746971479038752363842308638237453245345024642143635669235065245044711) := rfl
  have hInt19 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125772557518727389270928471926746971479038752363842308638237453245345024642143635669235065245044711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36012901693401889983695480681725178489678447195526932833094216914822648808784195078145075276566211093336357416850913947277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29821409078877347868225 : Int) * (42819716199277575922419061210607738352007748574269530507266848322186982228955202593489344422168557 : Int) * (36012901693401889983695480681725178489678447195526932833094216914822648808784195078145075276566211093336357416850913947277 : Int) = (425648091140029248793365898742278409908615039952961835716174230400279370967558173301744028437315645919667607971858133775 : Int) * 859000621531599458233921 * 125772557518727389270928471926746971479038752363842308638237453245345024642143635669235065245044711 := rfl
  have hBridge23 : ((q11EdgeS000G008082P04LogY ^ 2) * q11EdgeS000G008082P04LogH1) = N3.frac (425648091140029248793365898742278409908615039952961835716174230400279370967558173301744028437315645919667607971858133775) (36012901693401889983695480681725178489678447195526932833094216914822648808784195078145075276566211093336357416850913947277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36012901693401889983695480681725178489678447195526932833094216914822648808784195078145075276566211093336357416850913947277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36012901693401889983695480681725178489678447195526932833094216914822648808784195078145075276566211093336357416850913947277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36012901693401889983695480681725178489678447195526932833094216914822648808784195078145075276566211093336357416850913947277 + (425648091140029248793365898742278409908615039952961835716174230400279370967558173301744028437315645919667607971858133775 : Int) * 1) * (36012901693401889983695480681725178489678447195526932833094216914822648808784195078145075276566211093336357416850913947277 : Int) = (36438549784541919232488846580467456899587062235479894668810391145222928179751753251446819305003526739256025024822772081052 : Int) * 1 * 36012901693401889983695480681725178489678447195526932833094216914822648808784195078145075276566211093336357416850913947277 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082P04LogY ^ 2) * q11EdgeS000G008082P04LogH1)) = N3.frac (36438549784541919232488846580467456899587062235479894668810391145222928179751753251446819305003526739256025024822772081052) (36012901693401889983695480681725178489678447195526932833094216914822648808784195078145075276566211093336357416850913947277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36012901693401889983695480681725178489678447195526932833094216914822648808784195078145075276566211093336357416850913947277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36012901693401889983695480681725178489678447195526932833094216914822648808784195078145075276566211093336357416850913947277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36438549784541919232488846580467456899587062235479894668810391145222928179751753251446819305003526739256025024822772081052 : Int) * 36012901693401889983695480681725178489678447195526932833094216914822648808784195078145075276566211093336357416850913947277 = (36438549784541919232488846580467456899587062235479894668810391145222928179751753251446819305003526739256025024822772081052 : Int) * 36012901693401889983695480681725178489678447195526932833094216914822648808784195078145075276566211093336357416850913947277 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082P04LogY ^ 2) * q11EdgeS000G008082P04LogH1)) = q11EdgeS000G008082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P04LogY ^ 2) 0 5 q11EdgeS000G008082P04LogH1 q11EdgeS000G008082P04LogH0 q11EdgeS000G008082P04LogH1_exact hBridge32
theorem q11EdgeS000G008082P04LogP0_exact : (q11EdgeS000G008082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G008082P04LogP0 := by
  have hBridge1 : q11EdgeS000G008082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G008082P04LogP1_exact : (q11EdgeS000G008082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G008082P04LogP1 := by
  have hBridge1 : q11EdgeS000G008082P04LogP1 = N3.frac (29821409078877347868225) (859000621531599458233921) := rfl
  have hBridge2 : q11EdgeS000G008082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082P04LogY = N3.frac (-172688763615) (926822864161) := rfl
  have hInt4 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172688763615 : Int) * (-172688763615 : Int) * (859000621531599458233921 : Int) = (29821409078877347868225 : Int) * 926822864161 * 926822864161 := rfl
  have hBridge8 : (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) = N3.frac (29821409078877347868225) (859000621531599458233921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P04LogY ^ 2) = (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) := pow_two q11EdgeS000G008082P04LogY
  have hBridge10 : (q11EdgeS000G008082P04LogY ^ 2) = N3.frac (29821409078877347868225) (859000621531599458233921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29821409078877347868225 : Int) * (859000621531599458233921 : Int) = (29821409078877347868225 : Int) * 1 * 859000621531599458233921 := rfl
  have hBridge15 : (q11EdgeS000G008082P04LogP0 * (q11EdgeS000G008082P04LogY ^ 2)) = N3.frac (29821409078877347868225) (859000621531599458233921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29821409078877347868225 : Int) * 859000621531599458233921 = (29821409078877347868225 : Int) * 859000621531599458233921 := rfl
  have hBridge19 : (q11EdgeS000G008082P04LogP0 * (q11EdgeS000G008082P04LogY ^ 2)) = q11EdgeS000G008082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P04LogY ^ 2) 0 q11EdgeS000G008082P04LogP0 q11EdgeS000G008082P04LogP1 q11EdgeS000G008082P04LogP0_exact hBridge19
theorem q11EdgeS000G008082P04LogP2_exact : (q11EdgeS000G008082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G008082P04LogP2 := by
  have hBridge1 : q11EdgeS000G008082P04LogP2 = N3.frac (889316439449748309448867664774978951964650625) (737882067791674170775001388524480317684355034241) := rfl
  have hBridge2 : q11EdgeS000G008082P04LogP1 = N3.frac (29821409078877347868225) (859000621531599458233921) := rfl
  have hBridge3 : q11EdgeS000G008082P04LogY = N3.frac (-172688763615) (926822864161) := rfl
  have hInt4 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172688763615 : Int) * (-172688763615 : Int) * (859000621531599458233921 : Int) = (29821409078877347868225 : Int) * 926822864161 * 926822864161 := rfl
  have hBridge8 : (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) = N3.frac (29821409078877347868225) (859000621531599458233921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P04LogY ^ 2) = (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) := pow_two q11EdgeS000G008082P04LogY
  have hBridge10 : (q11EdgeS000G008082P04LogY ^ 2) = N3.frac (29821409078877347868225) (859000621531599458233921) := hBridge9.trans hBridge8
  have hInt11 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (737882067791674170775001388524480317684355034241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29821409078877347868225 : Int) * (29821409078877347868225 : Int) * (737882067791674170775001388524480317684355034241 : Int) = (889316439449748309448867664774978951964650625 : Int) * 859000621531599458233921 * 859000621531599458233921 := rfl
  have hBridge15 : (q11EdgeS000G008082P04LogP1 * (q11EdgeS000G008082P04LogY ^ 2)) = N3.frac (889316439449748309448867664774978951964650625) (737882067791674170775001388524480317684355034241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (737882067791674170775001388524480317684355034241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (737882067791674170775001388524480317684355034241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (889316439449748309448867664774978951964650625 : Int) * 737882067791674170775001388524480317684355034241 = (889316439449748309448867664774978951964650625 : Int) * 737882067791674170775001388524480317684355034241 := rfl
  have hBridge19 : (q11EdgeS000G008082P04LogP1 * (q11EdgeS000G008082P04LogY ^ 2)) = q11EdgeS000G008082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P04LogY ^ 2) 1 q11EdgeS000G008082P04LogP1 q11EdgeS000G008082P04LogP2 q11EdgeS000G008082P04LogP1_exact hBridge19
theorem q11EdgeS000G008082P04LogP3_exact : (q11EdgeS000G008082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G008082P04LogP3 := by
  have hBridge1 : q11EdgeS000G008082P04LogP3 = N3.frac (26520669341401601442542299326448979815708019791298804651400663890625) (633841154850069918803965601294877258383858512815201175336129055342688961) := rfl
  have hBridge2 : q11EdgeS000G008082P04LogP2 = N3.frac (889316439449748309448867664774978951964650625) (737882067791674170775001388524480317684355034241) := rfl
  have hBridge3 : q11EdgeS000G008082P04LogY = N3.frac (-172688763615) (926822864161) := rfl
  have hInt4 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172688763615 : Int) * (-172688763615 : Int) * (859000621531599458233921 : Int) = (29821409078877347868225 : Int) * 926822864161 * 926822864161 := rfl
  have hBridge8 : (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) = N3.frac (29821409078877347868225) (859000621531599458233921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P04LogY ^ 2) = (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) := pow_two q11EdgeS000G008082P04LogY
  have hBridge10 : (q11EdgeS000G008082P04LogY ^ 2) = N3.frac (29821409078877347868225) (859000621531599458233921) := hBridge9.trans hBridge8
  have hInt11 : (737882067791674170775001388524480317684355034241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (633841154850069918803965601294877258383858512815201175336129055342688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (889316439449748309448867664774978951964650625 : Int) * (29821409078877347868225 : Int) * (633841154850069918803965601294877258383858512815201175336129055342688961 : Int) = (26520669341401601442542299326448979815708019791298804651400663890625 : Int) * 737882067791674170775001388524480317684355034241 * 859000621531599458233921 := rfl
  have hBridge15 : (q11EdgeS000G008082P04LogP2 * (q11EdgeS000G008082P04LogY ^ 2)) = N3.frac (26520669341401601442542299326448979815708019791298804651400663890625) (633841154850069918803965601294877258383858512815201175336129055342688961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (633841154850069918803965601294877258383858512815201175336129055342688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (633841154850069918803965601294877258383858512815201175336129055342688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26520669341401601442542299326448979815708019791298804651400663890625 : Int) * 633841154850069918803965601294877258383858512815201175336129055342688961 = (26520669341401601442542299326448979815708019791298804651400663890625 : Int) * 633841154850069918803965601294877258383858512815201175336129055342688961 := rfl
  have hBridge19 : (q11EdgeS000G008082P04LogP2 * (q11EdgeS000G008082P04LogY ^ 2)) = q11EdgeS000G008082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P04LogY ^ 2) 2 q11EdgeS000G008082P04LogP2 q11EdgeS000G008082P04LogP3 q11EdgeS000G008082P04LogP2_exact hBridge19
theorem q11EdgeS000G008082P04LogP4_exact : (q11EdgeS000G008082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G008082P04LogP4 := by
  have hBridge1 : q11EdgeS000G008082P04LogP4 = N3.frac (790883729475577851212947630291974463318443774202179322974760499228008260818539578312890625) (544469945968516836670686025656913296446055205038278392373322308421407033082872881685000282446081) := rfl
  have hBridge2 : q11EdgeS000G008082P04LogP3 = N3.frac (26520669341401601442542299326448979815708019791298804651400663890625) (633841154850069918803965601294877258383858512815201175336129055342688961) := rfl
  have hBridge3 : q11EdgeS000G008082P04LogY = N3.frac (-172688763615) (926822864161) := rfl
  have hInt4 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172688763615 : Int) * (-172688763615 : Int) * (859000621531599458233921 : Int) = (29821409078877347868225 : Int) * 926822864161 * 926822864161 := rfl
  have hBridge8 : (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) = N3.frac (29821409078877347868225) (859000621531599458233921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P04LogY ^ 2) = (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) := pow_two q11EdgeS000G008082P04LogY
  have hBridge10 : (q11EdgeS000G008082P04LogY ^ 2) = N3.frac (29821409078877347868225) (859000621531599458233921) := hBridge9.trans hBridge8
  have hInt11 : (633841154850069918803965601294877258383858512815201175336129055342688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (544469945968516836670686025656913296446055205038278392373322308421407033082872881685000282446081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26520669341401601442542299326448979815708019791298804651400663890625 : Int) * (29821409078877347868225 : Int) * (544469945968516836670686025656913296446055205038278392373322308421407033082872881685000282446081 : Int) = (790883729475577851212947630291974463318443774202179322974760499228008260818539578312890625 : Int) * 633841154850069918803965601294877258383858512815201175336129055342688961 * 859000621531599458233921 := rfl
  have hBridge15 : (q11EdgeS000G008082P04LogP3 * (q11EdgeS000G008082P04LogY ^ 2)) = N3.frac (790883729475577851212947630291974463318443774202179322974760499228008260818539578312890625) (544469945968516836670686025656913296446055205038278392373322308421407033082872881685000282446081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (544469945968516836670686025656913296446055205038278392373322308421407033082872881685000282446081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (544469945968516836670686025656913296446055205038278392373322308421407033082872881685000282446081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (790883729475577851212947630291974463318443774202179322974760499228008260818539578312890625 : Int) * 544469945968516836670686025656913296446055205038278392373322308421407033082872881685000282446081 = (790883729475577851212947630291974463318443774202179322974760499228008260818539578312890625 : Int) * 544469945968516836670686025656913296446055205038278392373322308421407033082872881685000282446081 := rfl
  have hBridge19 : (q11EdgeS000G008082P04LogP3 * (q11EdgeS000G008082P04LogY ^ 2)) = q11EdgeS000G008082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P04LogY ^ 2) 3 q11EdgeS000G008082P04LogP3 q11EdgeS000G008082P04LogP4 q11EdgeS000G008082P04LogP3_exact hBridge19
theorem q11EdgeS000G008082P04LogP5_exact : (q11EdgeS000G008082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G008082P04LogP5 := by
  have hBridge1 : q11EdgeS000G008082P04LogP5 = N3.frac (23585267230519373665526765598089380884904046402544027774164221995715017430510617697244163901386698781881337890625) (467700021992232337450590658204223097268551262279570556273950869023670763750444091923962016578781962251121524894167713601) := rfl
  have hBridge2 : q11EdgeS000G008082P04LogP4 = N3.frac (790883729475577851212947630291974463318443774202179322974760499228008260818539578312890625) (544469945968516836670686025656913296446055205038278392373322308421407033082872881685000282446081) := rfl
  have hBridge3 : q11EdgeS000G008082P04LogY = N3.frac (-172688763615) (926822864161) := rfl
  have hInt4 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172688763615 : Int) * (-172688763615 : Int) * (859000621531599458233921 : Int) = (29821409078877347868225 : Int) * 926822864161 * 926822864161 := rfl
  have hBridge8 : (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) = N3.frac (29821409078877347868225) (859000621531599458233921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P04LogY ^ 2) = (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) := pow_two q11EdgeS000G008082P04LogY
  have hBridge10 : (q11EdgeS000G008082P04LogY ^ 2) = N3.frac (29821409078877347868225) (859000621531599458233921) := hBridge9.trans hBridge8
  have hInt11 : (544469945968516836670686025656913296446055205038278392373322308421407033082872881685000282446081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (467700021992232337450590658204223097268551262279570556273950869023670763750444091923962016578781962251121524894167713601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (790883729475577851212947630291974463318443774202179322974760499228008260818539578312890625 : Int) * (29821409078877347868225 : Int) * (467700021992232337450590658204223097268551262279570556273950869023670763750444091923962016578781962251121524894167713601 : Int) = (23585267230519373665526765598089380884904046402544027774164221995715017430510617697244163901386698781881337890625 : Int) * 544469945968516836670686025656913296446055205038278392373322308421407033082872881685000282446081 * 859000621531599458233921 := rfl
  have hBridge15 : (q11EdgeS000G008082P04LogP4 * (q11EdgeS000G008082P04LogY ^ 2)) = N3.frac (23585267230519373665526765598089380884904046402544027774164221995715017430510617697244163901386698781881337890625) (467700021992232337450590658204223097268551262279570556273950869023670763750444091923962016578781962251121524894167713601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (467700021992232337450590658204223097268551262279570556273950869023670763750444091923962016578781962251121524894167713601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (467700021992232337450590658204223097268551262279570556273950869023670763750444091923962016578781962251121524894167713601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23585267230519373665526765598089380884904046402544027774164221995715017430510617697244163901386698781881337890625 : Int) * 467700021992232337450590658204223097268551262279570556273950869023670763750444091923962016578781962251121524894167713601 = (23585267230519373665526765598089380884904046402544027774164221995715017430510617697244163901386698781881337890625 : Int) * 467700021992232337450590658204223097268551262279570556273950869023670763750444091923962016578781962251121524894167713601 := rfl
  have hBridge19 : (q11EdgeS000G008082P04LogP4 * (q11EdgeS000G008082P04LogY ^ 2)) = q11EdgeS000G008082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P04LogY ^ 2) 4 q11EdgeS000G008082P04LogP4 q11EdgeS000G008082P04LogP5 q11EdgeS000G008082P04LogP4_exact hBridge19
theorem q11EdgeS000G008082P04LogP6_exact : (q11EdgeS000G008082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G008082P04LogP6 := by
  have hBridge1 : q11EdgeS000G008082P04LogP6 = N3.frac (703345902315958852410227145403852874545640188000140341354093546670191269802163794399261772461238321498651790987923542147000761962890625) (401754609581670313353402579857478461666236807245318186061831574626513055346946992401532672274934018650124572143554943179026808357159433991259521) := rfl
  have hBridge2 : q11EdgeS000G008082P04LogP5 = N3.frac (23585267230519373665526765598089380884904046402544027774164221995715017430510617697244163901386698781881337890625) (467700021992232337450590658204223097268551262279570556273950869023670763750444091923962016578781962251121524894167713601) := rfl
  have hBridge3 : q11EdgeS000G008082P04LogY = N3.frac (-172688763615) (926822864161) := rfl
  have hInt4 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172688763615 : Int) * (-172688763615 : Int) * (859000621531599458233921 : Int) = (29821409078877347868225 : Int) * 926822864161 * 926822864161 := rfl
  have hBridge8 : (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) = N3.frac (29821409078877347868225) (859000621531599458233921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P04LogY ^ 2) = (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) := pow_two q11EdgeS000G008082P04LogY
  have hBridge10 : (q11EdgeS000G008082P04LogY ^ 2) = N3.frac (29821409078877347868225) (859000621531599458233921) := hBridge9.trans hBridge8
  have hInt11 : (467700021992232337450590658204223097268551262279570556273950869023670763750444091923962016578781962251121524894167713601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (401754609581670313353402579857478461666236807245318186061831574626513055346946992401532672274934018650124572143554943179026808357159433991259521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23585267230519373665526765598089380884904046402544027774164221995715017430510617697244163901386698781881337890625 : Int) * (29821409078877347868225 : Int) * (401754609581670313353402579857478461666236807245318186061831574626513055346946992401532672274934018650124572143554943179026808357159433991259521 : Int) = (703345902315958852410227145403852874545640188000140341354093546670191269802163794399261772461238321498651790987923542147000761962890625 : Int) * 467700021992232337450590658204223097268551262279570556273950869023670763750444091923962016578781962251121524894167713601 * 859000621531599458233921 := rfl
  have hBridge15 : (q11EdgeS000G008082P04LogP5 * (q11EdgeS000G008082P04LogY ^ 2)) = N3.frac (703345902315958852410227145403852874545640188000140341354093546670191269802163794399261772461238321498651790987923542147000761962890625) (401754609581670313353402579857478461666236807245318186061831574626513055346946992401532672274934018650124572143554943179026808357159433991259521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (401754609581670313353402579857478461666236807245318186061831574626513055346946992401532672274934018650124572143554943179026808357159433991259521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (401754609581670313353402579857478461666236807245318186061831574626513055346946992401532672274934018650124572143554943179026808357159433991259521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (703345902315958852410227145403852874545640188000140341354093546670191269802163794399261772461238321498651790987923542147000761962890625 : Int) * 401754609581670313353402579857478461666236807245318186061831574626513055346946992401532672274934018650124572143554943179026808357159433991259521 = (703345902315958852410227145403852874545640188000140341354093546670191269802163794399261772461238321498651790987923542147000761962890625 : Int) * 401754609581670313353402579857478461666236807245318186061831574626513055346946992401532672274934018650124572143554943179026808357159433991259521 := rfl
  have hBridge19 : (q11EdgeS000G008082P04LogP5 * (q11EdgeS000G008082P04LogY ^ 2)) = q11EdgeS000G008082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P04LogY ^ 2) 5 q11EdgeS000G008082P04LogP5 q11EdgeS000G008082P04LogP6 q11EdgeS000G008082P04LogP5_exact hBridge19
def q11EdgeS000G008082P04LogPositive : QI := ⟨((1109674611027 : Rat) / 1099511627776), ((277418653129 : Rat) / 274877906944)⟩
theorem q11EdgeS000G008082P04LogPositive_exact : logPos q11EdgeS000G008082P04LogArgument q11EdgeS000G008082P04LogK = q11EdgeS000G008082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G008082P04LogArgument q11EdgeS000G008082P04LogK q11EdgeS000G008082P04LogDown q11EdgeS000G008082P04LogUp q11EdgeS000G008082P04LogY q11EdgeS000G008082P04LogH0 q11EdgeS000G008082P04LogP6 q11EdgeS000G008082P04LogPositive
    q11EdgeS000G008082P04LogDown_exact q11EdgeS000G008082P04LogUp_exact q11EdgeS000G008082P04LogY_exact q11EdgeS000G008082P04LogH0_exact q11EdgeS000G008082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P04LogDown = N3.frac (377067050273) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G008082P04LogUp = N3.frac (754134100547) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G008082P04LogY = N3.frac (-172688763615) (926822864161) := rfl
  have hBridge7 : q11EdgeS000G008082P04LogH0 = N3.frac (36438549784541919232488846580467456899587062235479894668810391145222928179751753251446819305003526739256025024822772081052) (36012901693401889983695480681725178489678447195526932833094216914822648808784195078145075276566211093336357416850913947277) := rfl
  have hBridge8 : q11EdgeS000G008082P04LogP6 = N3.frac (703345902315958852410227145403852874545640188000140341354093546670191269802163794399261772461238321498651790987923542147000761962890625) (401754609581670313353402579857478461666236807245318186061831574626513055346946992401532672274934018650124572143554943179026808357159433991259521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (377067050273 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377067050272 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G008082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (926822864161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926822864160 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-172688763615 : Int) * 1 < (0 : Int) * 926822864161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172688763614 rfl
  have hBridge16 : q11EdgeS000G008082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G008082P04LogY) = N3.frac (172688763615) (926822864161) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-172688763615) (926822864161))
  have hInt18 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36012901693401889983695480681725178489678447195526932833094216914822648808784195078145075276566211093336357416850913947277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33377580694227266750339262996668174778472726605669269875983852288961340344310002498475377882904044970681734082440559469745811286839597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-172688763615 : Int) * (36438549784541919232488846580467456899587062235479894668810391145222928179751753251446819305003526739256025024822772081052 : Int) * (33377580694227266750339262996668174778472726605669269875983852288961340344310002498475377882904044970681734082440559469745811286839597 : Int) = (-6292528110216168671397688655258345740732990981495080996547296349733091380911272746620907435705372615816715446476144195173810448522980 : Int) * 926822864161 * 36012901693401889983695480681725178489678447195526932833094216914822648808784195078145075276566211093336357416850913947277 := rfl
  have hBridge22 : (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogH0) = N3.frac (-6292528110216168671397688655258345740732990981495080996547296349733091380911272746620907435705372615816715446476144195173810448522980) (33377580694227266750339262996668174778472726605669269875983852288961340344310002498475377882904044970681734082440559469745811286839597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33377580694227266750339262996668174778472726605669269875983852288961340344310002498475377882904044970681734082440559469745811286839597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33377580694227266750339262996668174778472726605669269875983852288961340344310002498475377882904044970681734082440559469745811286839597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6292528110216168671397688655258345740732990981495080996547296349733091380911272746620907435705372615816715446476144195173810448522980 : Int) * (33377580694227266750339262996668174778472726605669269875983852288961340344310002498475377882904044970681734082440559469745811286839597 : Int) = (-12585056220432337342795377310516691481465981962990161993094592699466182761822545493241814871410745231633430892952288390347620897045960 : Int) * 1 * 33377580694227266750339262996668174778472726605669269875983852288961340344310002498475377882904044970681734082440559469745811286839597 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogH0)) = N3.frac (-12585056220432337342795377310516691481465981962990161993094592699466182761822545493241814871410745231633430892952288390347620897045960) (33377580694227266750339262996668174778472726605669269875983852288961340344310002498475377882904044970681734082440559469745811286839597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (401754609581670313353402579857478461666236807245318186061831574626513055346946992401532672274934018650124572143554943179026808357159433991259521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (372355357942368013868626943658394715016869842121585877763607849036929443804916527064633215084074502812602246913534267693655237106184957661900769093080926881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172688763615 : Int) * (703345902315958852410227145403852874545640188000140341354093546670191269802163794399261772461238321498651790987923542147000761962890625 : Int) * (372355357942368013868626943658394715016869842121585877763607849036929443804916527064633215084074502812602246913534267693655237106184957661900769093080926881 : Int) = (121459934264619499305936388521102182762650308954400394994922469493525630557702551306525577155064701251460051675109915889516904163834502542724609375 : Int) * 926822864161 * 401754609581670313353402579857478461666236807245318186061831574626513055346946992401532672274934018650124572143554943179026808357159433991259521 := rfl
  have hBridge32 : ((-q11EdgeS000G008082P04LogY) * q11EdgeS000G008082P04LogP6) = N3.frac (121459934264619499305936388521102182762650308954400394994922469493525630557702551306525577155064701251460051675109915889516904163834502542724609375) (372355357942368013868626943658394715016869842121585877763607849036929443804916527064633215084074502812602246913534267693655237106184957661900769093080926881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (926822864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-172688763615 : Int) * (-172688763615 : Int) * (859000621531599458233921 : Int) = (29821409078877347868225 : Int) * 926822864161 * 926822864161 := rfl
  have hBridge37 : (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) = N3.frac (29821409078877347868225) (859000621531599458233921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G008082P04LogY ^ 2) = (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogY) := pow_two q11EdgeS000G008082P04LogY
  have hBridge39 : (q11EdgeS000G008082P04LogY ^ 2) = N3.frac (29821409078877347868225) (859000621531599458233921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 859000621531599458233921 - (29821409078877347868225 : Int) * 1) * (859000621531599458233921 : Int) = (829179212452722110365696 : Int) * 1 * 859000621531599458233921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G008082P04LogY ^ 2)) = N3.frac (829179212452722110365696) (859000621531599458233921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (372355357942368013868626943658394715016869842121585877763607849036929443804916527064633215084074502812602246913534267693655237106184957661900769093080926881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (859000621531599458233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (359428520436578529399376514240787593370401249178815586214853511881649840726149027417818210105408309250396718522078007270425988348809749300591763503139782656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (829179212452722110365696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (121459934264619499305936388521102182762650308954400394994922469493525630557702551306525577155064701251460051675109915889516904163834502542724609375 : Int) * 859000621531599458233921 * (359428520436578529399376514240787593370401249178815586214853511881649840726149027417818210105408309250396718522078007270425988348809749300591763503139782656 : Int) = (121459934264619499305936388521102182762650308954400394994922469493525630557702551306525577155064701251460051675109915889516904163834502542724609375 : Int) * 372355357942368013868626943658394715016869842121585877763607849036929443804916527064633215084074502812602246913534267693655237106184957661900769093080926881 * (829179212452722110365696 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G008082P04LogY) * q11EdgeS000G008082P04LogP6) / ((1 : Rat) - (q11EdgeS000G008082P04LogY ^ 2))) = N3.frac (121459934264619499305936388521102182762650308954400394994922469493525630557702551306525577155064701251460051675109915889516904163834502542724609375) (359428520436578529399376514240787593370401249178815586214853511881649840726149027417818210105408309250396718522078007270425988348809749300591763503139782656) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (359428520436578529399376514240787593370401249178815586214853511881649840726149027417818210105408309250396718522078007270425988348809749300591763503139782656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (179714260218289264699688257120393796685200624589407793107426755940824920363074513708909105052704154625198359261039003635212994174404874650295881751569891328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (121459934264619499305936388521102182762650308954400394994922469493525630557702551306525577155064701251460051675109915889516904163834502542724609375 : Int) * (179714260218289264699688257120393796685200624589407793107426755940824920363074513708909105052704154625198359261039003635212994174404874650295881751569891328 : Int) = (121459934264619499305936388521102182762650308954400394994922469493525630557702551306525577155064701251460051675109915889516904163834502542724609375 : Int) * 1 * 359428520436578529399376514240787593370401249178815586214853511881649840726149027417818210105408309250396718522078007270425988348809749300591763503139782656 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G008082P04LogY) * q11EdgeS000G008082P04LogP6) / ((1 : Rat) - (q11EdgeS000G008082P04LogY ^ 2)))) = N3.frac (121459934264619499305936388521102182762650308954400394994922469493525630557702551306525577155064701251460051675109915889516904163834502542724609375) (179714260218289264699688257120393796685200624589407793107426755940824920363074513708909105052704154625198359261039003635212994174404874650295881751569891328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G008082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G008082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G008082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G008082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((754134100547 : Int) * 549755813888 - (377067050273 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G008082P04LogUp - q11EdgeS000G008082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (754134100546 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (377067050273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (754134100546 : Int) = (1 : Int) * 1099511627776 * (377067050273 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G008082P04LogUp - q11EdgeS000G008082P04LogDown) / q11EdgeS000G008082P04LogDown) = N3.frac (1) (754134100546) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (33377580694227266750339262996668174778472726605669269875983852288961340344310002498475377882904044970681734082440559469745811286839597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (179714260218289264699688257120393796685200624589407793107426755940824920363074513708909105052704154625198359261039003635212994174404874650295881751569891328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13837998036808273381875995798270322344760448093384400069271860207443518867956737555586001089058219906140273663100003279911400551429175348072782894870881632256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12585056220432337342795377310516691481465981962990161993094592699466182761822545493241814871410745231633430892952288390347620897045960 : Int) * 179714260218289264699688257120393796685200624589407793107426755940824920363074513708909105052704154625198359261039003635212994174404874650295881751569891328 - (121459934264619499305936388521102182762650308954400394994922469493525630557702551306525577155064701251460051675109915889516904163834502542724609375 : Int) * 33377580694227266750339262996668174778472726605669269875983852288961340344310002498475377882904044970681734082440559469745811286839597) * (13837998036808273381875995798270322344760448093384400069271860207443518867956737555586001089058219906140273663100003279911400551429175348072782894870881632256 : Int) = (-5217633512118073432576852661170226969436475866490780259838608215957811130909297683604253847135032353444769841276216133848039510854332051500668370660654615955 : Int) * 33377580694227266750339262996668174778472726605669269875983852288961340344310002498475377882904044970681734082440559469745811286839597 * 179714260218289264699688257120393796685200624589407793107426755940824920363074513708909105052704154625198359261039003635212994174404874650295881751569891328 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P04LogY) * q11EdgeS000G008082P04LogP6) / ((1 : Rat) - (q11EdgeS000G008082P04LogY ^ 2))))) = N3.frac (-5217633512118073432576852661170226969436475866490780259838608215957811130909297683604253847135032353444769841276216133848039510854332051500668370660654615955) (13837998036808273381875995798270322344760448093384400069271860207443518867956737555586001089058219906140273663100003279911400551429175348072782894870881632256) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G008082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13837998036808273381875995798270322344760448093384400069271860207443518867956737555586001089058219906140273663100003279911400551429175348072782894870881632256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6598471659092079821527479075560723469143127485935401949535303214761504587152832773011208099869832947797905761289598121600818896975124048267737815318528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5217633512118073432576852661170226969436475866490780259838608215957811130909297683604253847135032353444769841276216133848039510854332051500668370660654615955 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 13837998036808273381875995798270322344760448093384400069271860207443518867956737555586001089058219906140273663100003279911400551429175348072782894870881632256) * (6598471659092079821527479075560723469143127485935401949535303214761504587152832773011208099869832947797905761289598121600818896975124048267737815318528000000000000000000000 : Int) = (6659462516544986983738356075857056420737192151036836138231264167474873108763205657884326892778954909901632663573144434954553164129367712600391125525878765334400401990096977 : Int) * 13837998036808273381875995798270322344760448093384400069271860207443518867956737555586001089058219906140273663100003279911400551429175348072782894870881632256 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P04LogY) * q11EdgeS000G008082P04LogP6) / ((1 : Rat) - (q11EdgeS000G008082P04LogY ^ 2))))) + ((q11EdgeS000G008082P04LogK : Rat) * L2.lo)) = N3.frac (6659462516544986983738356075857056420737192151036836138231264167474873108763205657884326892778954909901632663573144434954553164129367712600391125525878765334400401990096977) (6598471659092079821527479075560723469143127485935401949535303214761504587152832773011208099869832947797905761289598121600818896975124048267737815318528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (33377580694227266750339262996668174778472726605669269875983852288961340344310002498475377882904044970681734082440559469745811286839597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (179714260218289264699688257120393796685200624589407793107426755940824920363074513708909105052704154625198359261039003635212994174404874650295881751569891328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13837998036808273381875995798270322344760448093384400069271860207443518867956737555586001089058219906140273663100003279911400551429175348072782894870881632256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12585056220432337342795377310516691481465981962990161993094592699466182761822545493241814871410745231633430892952288390347620897045960 : Int) * 179714260218289264699688257120393796685200624589407793107426755940824920363074513708909105052704154625198359261039003635212994174404874650295881751569891328 + (121459934264619499305936388521102182762650308954400394994922469493525630557702551306525577155064701251460051675109915889516904163834502542724609375 : Int) * 33377580694227266750339262996668174778472726605669269875983852288961340344310002498475377882904044970681734082440559469745811286839597) * (13837998036808273381875995798270322344760448093384400069271860207443518867956737555586001089058219906140273663100003279911400551429175348072782894870881632256 : Int) = (-5217633493413243555825449768056023137186739721042632680860947386739750828906350577718060945930093471564805848551368175881112463868728810270154979081064772205 : Int) * 33377580694227266750339262996668174778472726605669269875983852288961340344310002498475377882904044970681734082440559469745811286839597 * 179714260218289264699688257120393796685200624589407793107426755940824920363074513708909105052704154625198359261039003635212994174404874650295881751569891328 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P04LogY) * q11EdgeS000G008082P04LogP6) / ((1 : Rat) - (q11EdgeS000G008082P04LogY ^ 2))))) = N3.frac (-5217633493413243555825449768056023137186739721042632680860947386739750828906350577718060945930093471564805848551368175881112463868728810270154979081064772205) (13837998036808273381875995798270322344760448093384400069271860207443518867956737555586001089058219906140273663100003279911400551429175348072782894870881632256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13837998036808273381875995798270322344760448093384400069271860207443518867956737555586001089058219906140273663100003279911400551429175348072782894870881632256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (754134100546 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13837998036808273381875995798270322344760448093384400069271860207443518867956737555586001089058219906140273663100003279911400551429175348072782894870881632256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5217633493413243555825449768056023137186739721042632680860947386739750828906350577718060945930093471564805848551368175881112463868728810270154979081064772205 : Int) * 754134100546 + (1 : Int) * 13837998036808273381875995798270322344760448093384400069271860207443518867956737555586001089058219906140273663100003279911400551429175348072782894870881632256) * (13837998036808273381875995798270322344760448093384400069271860207443518867956737555586001089058219906140273663100003279911400551429175348072782894870881632256 : Int) = (-5217633493394894036785282460960448694757884326785025972944237165644128605366487064298907430356764826717661580947503686062405165208056636073679619809023849069 : Int) * 13837998036808273381875995798270322344760448093384400069271860207443518867956737555586001089058219906140273663100003279911400551429175348072782894870881632256 * 754134100546 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P04LogY) * q11EdgeS000G008082P04LogP6) / ((1 : Rat) - (q11EdgeS000G008082P04LogY ^ 2))))) + ((q11EdgeS000G008082P04LogUp - q11EdgeS000G008082P04LogDown) / q11EdgeS000G008082P04LogDown)) = N3.frac (-5217633493394894036785282460960448694757884326785025972944237165644128605366487064298907430356764826717661580947503686062405165208056636073679619809023849069) (13837998036808273381875995798270322344760448093384400069271860207443518867956737555586001089058219906140273663100003279911400551429175348072782894870881632256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G008082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13837998036808273381875995798270322344760448093384400069271860207443518867956737555586001089058219906140273663100003279911400551429175348072782894870881632256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6598471659092079821527479075560723469143127485935401949535303214761504587152832773011208099869832947797905761289598121600818896975124048267737815318528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5217633493394894036785282460960448694757884326785025972944237165644128605366487064298907430356764826717661580947503686062405165208056636073679619809023849069 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 13837998036808273381875995798270322344760448093384400069271860207443518867956737555586001089058219906140273663100003279911400551429175348072782894870881632256) * (6598471659092079821527479075560723469143127485935401949535303214761504587152832773011208099869832947797905761289598121600818896975124048267737815318528000000000000000000000 : Int) = (6659462525472894639368108328570924953605741274468182522081310299801214416251339250356514628581691669963984015552795355630743966213563527680467129532497797994954127132452783 : Int) * 13837998036808273381875995798270322344760448093384400069271860207443518867956737555586001089058219906140273663100003279911400551429175348072782894870881632256 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P04LogY) * q11EdgeS000G008082P04LogP6) / ((1 : Rat) - (q11EdgeS000G008082P04LogY ^ 2))))) + ((q11EdgeS000G008082P04LogUp - q11EdgeS000G008082P04LogDown) / q11EdgeS000G008082P04LogDown)) + ((q11EdgeS000G008082P04LogK : Rat) * L2.hi)) = N3.frac (6659462525472894639368108328570924953605741274468182522081310299801214416251339250356514628581691669963984015552795355630743966213563527680467129532497797994954127132452783) (6598471659092079821527479075560723469143127485935401949535303214761504587152832773011208099869832947797905761289598121600818896975124048267737815318528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6598471659092079821527479075560723469143127485935401949535303214761504587152832773011208099869832947797905761289598121600818896975124048267737815318528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109674611027 : Int) * 6598471659092079821527479075560723469143127485935401949535303214761504587152832773011208099869832947797905761289598121600818896975124048267737815318528000000000000000000000 ≤ (6659462516544986983738356075857056420737192151036836138231264167474873108763205657884326892778954909901632663573144434954553164129367712600391125525878765334400401990096977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3948946092951406487164481920512433944562976884153932069583960073185814243859098463072287462941678101081508627097946009070422370338258874417384779451450961080277013366833152 rfl
  have hInt115 : (6659462516544986983738356075857056420737192151036836138231264167474873108763205657884326892778954909901632663573144434954553164129367712600391125525878765334400401990096977 : Int) * 1099511627776 < ((1109674611027 : Int)+1) * 6598471659092079821527479075560723469143127485935401949535303214761504587152832773011208099869832947797905761289598121600818896975124048267737815318528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2649525566140673334362997155048289524580150601781469879951343141575690343293734309938920636928154846716397134191652112530396526636865173850353035867077038919722986633166847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P04LogY) * q11EdgeS000G008082P04LogP6) / ((1 : Rat) - (q11EdgeS000G008082P04LogY ^ 2))))) + ((q11EdgeS000G008082P04LogK : Rat) * L2.lo))) = N3.frac (1109674611027) 1099511627776 := root129_rdn_cert (1109674611027 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6598471659092079821527479075560723469143127485935401949535303214761504587152832773011208099869832947797905761289598121600818896975124048267737815318528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109674612516 : Int)-1) * 6598471659092079821527479075560723469143127485935401949535303214761504587152832773011208099869832947797905761289598121600818896975124048267737815318528000000000000000000000 < (6659462525472894639368108328570924953605741274468182522081310299801214416251339250356514628581691669963984015552795355630743966213563527680467129532497797994954127132452783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1761396439217581811304121630519317199006882902531372007881401146892892623685689622725563948418534046978039649111544473805097713975130003138706064389721357852406591791300607 rfl
  have hInt119 : (6659462525472894639368108328570924953605741274468182522081310299801214416251339250356514628581691669963984015552795355630743966213563527680467129532497797994954127132452783 : Int) * 1099511627776 ≤ (1109674612516 : Int) * 6598471659092079821527479075560723469143127485935401949535303214761504587152832773011208099869832947797905761289598121600818896975124048267737815318528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4837075219874498010223357445041406270136244583404029941653902067868611963467143150285644151451298900819866112178053647795721182999994045129031750928806642147593408208699392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P04LogY) * q11EdgeS000G008082P04LogP6) / ((1 : Rat) - (q11EdgeS000G008082P04LogY ^ 2))))) + ((q11EdgeS000G008082P04LogUp - q11EdgeS000G008082P04LogDown) / q11EdgeS000G008082P04LogDown)) + ((q11EdgeS000G008082P04LogK : Rat) * L2.hi))) = N3.frac (1109674612516) 1099511627776 := root129_rup_cert (1109674612516 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G008082P04LogPositive.lo = N3.frac (1109674611027) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G008082P04LogPositive.hi = N3.frac (277418653129) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109674611027 : Int) * 1099511627776 = (1109674611027 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P04LogY) * q11EdgeS000G008082P04LogP6) / ((1 : Rat) - (q11EdgeS000G008082P04LogY ^ 2))))) + ((q11EdgeS000G008082P04LogK : Rat) * L2.lo))) = q11EdgeS000G008082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109674612516 : Int) * 274877906944 = (277418653129 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G008082P04LogY * q11EdgeS000G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P04LogY) * q11EdgeS000G008082P04LogP6) / ((1 : Rat) - (q11EdgeS000G008082P04LogY ^ 2))))) + ((q11EdgeS000G008082P04LogUp - q11EdgeS000G008082P04LogDown) / q11EdgeS000G008082P04LogDown)) + ((q11EdgeS000G008082P04LogK : Rat) * L2.hi))) = q11EdgeS000G008082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G008082P04LogValue : QI := ⟨((1109674611027 : Rat) / 1099511627776), ((277418653129 : Rat) / 274877906944)⟩
theorem q11EdgeS000G008082P04LogValue_exact : logI q11EdgeS000G008082P04LogArgument = q11EdgeS000G008082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G008082P04LogArgument q11EdgeS000G008082P04LogK q11EdgeS000G008082P04LogPositive q11EdgeS000G008082P04LogValue q11EdgeS000G008082P04LogK_exact q11EdgeS000G008082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P04LogArgument = N3.frac (68593927551410499139230915465917096745351641) (25002125246348756772881966719283316025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25002125246348756772881966719283316025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25002125246348756772881966719283316024999999 rfl
  have hInt7 : (0 : Int) * 25002125246348756772881966719283316025000000 < (68593927551410499139230915465917096745351641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68593927551410499139230915465917096745351640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G008082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082P04LogPositive.lo = N3.frac (1109674611027) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G008082P04LogPositive.hi = N3.frac (277418653129) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G008082P04LogValue.lo = N3.frac (1109674611027) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G008082P04LogValue.hi = N3.frac (277418653129) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1109674611027 : Int) * 1099511627776 = (1109674611027 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G008082P04LogPositive.lo = q11EdgeS000G008082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (277418653129 : Int) * 274877906944 = (277418653129 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G008082P04LogPositive.hi = q11EdgeS000G008082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G008082P04AtanMagnitude : Rat := ((8281808689389420276379 : Rat) / 74648400950000000000)
def q11EdgeS000G008082P04AtanReduced : Rat := ((74648400950000000000 : Rat) / 8281808689389420276379)
def q11EdgeS000G008082P04AtanRatio : Rat := ((74648400950000000000 : Rat) / 8281808689389420276379)
def q11EdgeS000G008082P04AtanDown : Rat := ((4955245159 : Rat) / 549755813888)
def q11EdgeS000G008082P04AtanUp : Rat := ((9910490319 : Rat) / 1099511627776)
def q11EdgeS000G008082P04AtanIndex : Nat := 0
theorem q11EdgeS000G008082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G008082P04AtanArgument = q11EdgeS000G008082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G008082P04AtanArgument = N3.frac (8281808689389420276379) (74648400950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt5 : (0 : Int) * 74648400950000000000 ≤ (8281808689389420276379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281808689389420276379 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G008082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G008082P04AtanMagnitude = N3.frac (8281808689389420276379) (74648400950000000000) := rfl
  have hInt8 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8281808689389420276379 : Int) * 74648400950000000000 = (8281808689389420276379 : Int) * 74648400950000000000 := rfl
  have hBridge11 : q11EdgeS000G008082P04AtanArgument = q11EdgeS000G008082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G008082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G008082P04AtanMagnitude = q11EdgeS000G008082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G008082P04AtanMagnitude = N3.frac (8281808689389420276379) (74648400950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt5 : (1 : Int) * 74648400950000000000 < (8281808689389420276379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8207160288439420276378 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G008082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8281808689389420276379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8281808689389420276379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 74648400950000000000 * (8281808689389420276379 : Int) = (74648400950000000000 : Int) * 1 * (8281808689389420276379 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G008082P04AtanMagnitude) = N3.frac (74648400950000000000) (8281808689389420276379) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G008082P04AtanReduced = N3.frac (74648400950000000000) (8281808689389420276379) := rfl
  have hInt14 : (8281808689389420276379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8281808689389420276379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (74648400950000000000 : Int) * 8281808689389420276379 = (74648400950000000000 : Int) * 8281808689389420276379 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G008082P04AtanMagnitude) = q11EdgeS000G008082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G008082P04AtanIndex_exact : atIdx q11EdgeS000G008082P04AtanReduced = q11EdgeS000G008082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G008082P04AtanReduced = N3.frac (74648400950000000000) (8281808689389420276379) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8281808689389420276379 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8281808689389420276378 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (74648400950000000000 : Int) * 8 < (1 : Int) * 8281808689389420276379 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7684621481789420276378 rfl
  have hBridge13 : q11EdgeS000G008082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G008082P04AtanIndex]
theorem q11EdgeS000G008082P04AtanRatio_exact : (q11EdgeS000G008082P04AtanReduced - (q11EdgeS000G008082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G008082P04AtanReduced * ((q11EdgeS000G008082P04AtanIndex : Rat) / 4)) = q11EdgeS000G008082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G008082P04AtanReduced = N3.frac (74648400950000000000) (8281808689389420276379) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G008082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G008082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G008082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G008082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8281808689389420276379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8281808689389420276379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((74648400950000000000 : Int) * 1 - (0 : Int) * 8281808689389420276379) * (8281808689389420276379 : Int) = (74648400950000000000 : Int) * 8281808689389420276379 * 1 := rfl
  have hBridge16 : (q11EdgeS000G008082P04AtanReduced - ((q11EdgeS000G008082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (74648400950000000000) (8281808689389420276379) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8281808689389420276379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74648400950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8281808689389420276379 * 1 := rfl
  have hBridge22 : (q11EdgeS000G008082P04AtanReduced * ((q11EdgeS000G008082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G008082P04AtanReduced * ((q11EdgeS000G008082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8281808689389420276379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8281808689389420276379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (74648400950000000000 : Int) * 1 * (8281808689389420276379 : Int) = (74648400950000000000 : Int) * 8281808689389420276379 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082P04AtanReduced - ((q11EdgeS000G008082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082P04AtanReduced * ((q11EdgeS000G008082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (74648400950000000000) (8281808689389420276379) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G008082P04AtanRatio = N3.frac (74648400950000000000) (8281808689389420276379) := rfl
  have hInt35 : (8281808689389420276379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8281808689389420276379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (74648400950000000000 : Int) * 8281808689389420276379 = (74648400950000000000 : Int) * 8281808689389420276379 := rfl
  have hBridge38 : ((q11EdgeS000G008082P04AtanReduced - ((q11EdgeS000G008082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082P04AtanReduced * ((q11EdgeS000G008082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G008082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G008082P04AtanDown_exact : rdn q11EdgeS000G008082P04AtanRatio = q11EdgeS000G008082P04AtanDown := by
  have hBridge1 : q11EdgeS000G008082P04AtanRatio = N3.frac (74648400950000000000) (8281808689389420276379) := rfl
  have hInt2 : 0 < (8281808689389420276379 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9910490318 : Int) * 8281808689389420276379 ≤ (74648400950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7687885806513036401478 rfl
  have hInt4 : (74648400950000000000 : Int) * 1099511627776 < ((9910490318 : Int)+1) * 8281808689389420276379 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 593922882876383874900 rfl
  have hBridge5 : (rdn q11EdgeS000G008082P04AtanRatio) = N3.frac (9910490318) 1099511627776 := root129_rdn_cert (9910490318 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082P04AtanDown = N3.frac (4955245159) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9910490318 : Int) * 549755813888 = (4955245159 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G008082P04AtanRatio) = q11EdgeS000G008082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G008082P04AtanUp_exact : rup q11EdgeS000G008082P04AtanRatio = q11EdgeS000G008082P04AtanUp := by
  have hBridge1 : q11EdgeS000G008082P04AtanRatio = N3.frac (74648400950000000000) (8281808689389420276379) := rfl
  have hInt2 : 0 < (8281808689389420276379 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9910490319 : Int)-1) * 8281808689389420276379 < (74648400950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7687885806513036401477 rfl
  have hInt4 : (74648400950000000000 : Int) * 1099511627776 ≤ (9910490319 : Int) * 8281808689389420276379 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593922882876383874901 rfl
  have hBridge5 : (rup q11EdgeS000G008082P04AtanRatio) = N3.frac (9910490319) 1099511627776 := root129_rup_cert (9910490319 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082P04AtanUp = N3.frac (9910490319) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9910490319 : Int) * 1099511627776 = (9910490319 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G008082P04AtanRatio) = q11EdgeS000G008082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G008082P04AtanH0 : Rat := ((8737552275036669906863539071571403542207220546205730947797577393239024956264264158551563580507952919629708536493411265717 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G008082P04AtanH1 : Rat := ((9636503019973804408201672105403793300622653363131508771677805465638261801322247724376450557396603 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G008082P04AtanH2 : Rat := ((19130530708709624195020301785993472545301480528847320638044863524195314517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G008082P04AtanH3 : Rat := ((9042469992071895018400191919383418153356558531679 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G008082P04AtanH4 : Rat := ((3324325013848958094024455 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G008082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082P04AtanP1 : Rat := ((24554454585792935281 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G008082P04AtanP2 : Rat := ((602921240005767708917946173129854548961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G008082P04AtanP3 : Rat := ((14804402206531585869550050659483138684852129302454518793041 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G008082P04AtanP4 : Rat := ((363514021650092548425567596379575327173699734285502404323644356391864746179521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G008082P04AtanP5 : Rat := ((8925888535906147334267069016711726342292859676653080745488533173914141926207248070179637160580401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G008082P04AtanP6 : Rat := ((219170324692757288475972979958033149808590894123376946837436611177580344150835726035185818964014406907991447390027681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G008082P04AtanH6_exact : hsum (-q11EdgeS000G008082P04AtanDown ^ 2) 6 0 = q11EdgeS000G008082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G008082P04AtanDown = N3.frac (4955245159) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4955245159 : Int) * (4955245159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24554454585792935281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P04AtanDown ^ 2) = (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) := pow_two q11EdgeS000G008082P04AtanDown
  have hBridge8 : (q11EdgeS000G008082P04AtanDown ^ 2) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P04AtanDown ^ 2)) = N3.frac (-24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G008082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G008082P04AtanH5_exact : hsum (-q11EdgeS000G008082P04AtanDown ^ 2) 5 1 = q11EdgeS000G008082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G008082P04AtanDown = N3.frac (4955245159) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4955245159 : Int) * (4955245159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24554454585792935281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P04AtanDown ^ 2) = (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) := pow_two q11EdgeS000G008082P04AtanDown
  have hBridge8 : (q11EdgeS000G008082P04AtanDown ^ 2) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P04AtanDown ^ 2)) = N3.frac (-24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-24554454585792935281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P04AtanDown ^ 2)) * q11EdgeS000G008082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082P04AtanDown ^ 2)) * q11EdgeS000G008082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082P04AtanDown ^ 2)) * q11EdgeS000G008082P04AtanH6)) = q11EdgeS000G008082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P04AtanDown ^ 2) 5 0 q11EdgeS000G008082P04AtanH6 q11EdgeS000G008082P04AtanH5 q11EdgeS000G008082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c6006815a4da1ede : q11EdgeS000G008082P04AtanH4 = N3.frac (3324325013848958094024455) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G008082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P04AtanH4_exact : hsum (-q11EdgeS000G008082P04AtanDown ^ 2) 4 2 = q11EdgeS000G008082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G008082P04AtanDown = N3.frac (4955245159) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4955245159 : Int) * (4955245159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24554454585792935281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P04AtanDown ^ 2) = (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) := pow_two q11EdgeS000G008082P04AtanDown
  have hBridge8 : (q11EdgeS000G008082P04AtanDown ^ 2) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P04AtanDown ^ 2)) = N3.frac (-24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P04AtanH4 = N3.frac (3324325013848958094024455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c6006815a4da1ede
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-24554454585792935281 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-24554454585792935281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P04AtanDown ^ 2)) * q11EdgeS000G008082P04AtanH5) = N3.frac (-24554454585792935281) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-24554454585792935281 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324325013848958094024455 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082P04AtanDown ^ 2)) * q11EdgeS000G008082P04AtanH5)) = N3.frac (3324325013848958094024455) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324325013848958094024455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324325013848958094024455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082P04AtanDown ^ 2)) * q11EdgeS000G008082P04AtanH5)) = q11EdgeS000G008082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P04AtanDown ^ 2) 4 1 q11EdgeS000G008082P04AtanH5 q11EdgeS000G008082P04AtanH4 q11EdgeS000G008082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_374b3995314cb38b : q11EdgeS000G008082P04AtanH3 = N3.frac (9042469992071895018400191919383418153356558531679) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G008082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P04AtanH3_exact : hsum (-q11EdgeS000G008082P04AtanDown ^ 2) 3 3 = q11EdgeS000G008082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G008082P04AtanDown = N3.frac (4955245159) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4955245159 : Int) * (4955245159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24554454585792935281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P04AtanDown ^ 2) = (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) := pow_two q11EdgeS000G008082P04AtanDown
  have hBridge8 : (q11EdgeS000G008082P04AtanDown ^ 2) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P04AtanDown ^ 2)) = N3.frac (-24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P04AtanH3 = N3.frac (9042469992071895018400191919383418153356558531679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_374b3995314cb38b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P04AtanH4 = N3.frac (3324325013848958094024455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c6006815a4da1ede
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-24554454585792935281 : Int) * (3324325013848958094024455 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-81626987580969712158283292654718680646296855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P04AtanDown ^ 2)) * q11EdgeS000G008082P04AtanH4) = N3.frac (-81626987580969712158283292654718680646296855) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-81626987580969712158283292654718680646296855 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042469992071895018400191919383418153356558531679 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082P04AtanDown ^ 2)) * q11EdgeS000G008082P04AtanH4)) = N3.frac (9042469992071895018400191919383418153356558531679) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042469992071895018400191919383418153356558531679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042469992071895018400191919383418153356558531679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082P04AtanDown ^ 2)) * q11EdgeS000G008082P04AtanH4)) = q11EdgeS000G008082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P04AtanDown ^ 2) 3 2 q11EdgeS000G008082P04AtanH4 q11EdgeS000G008082P04AtanH3 q11EdgeS000G008082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_32c4d5a9eba00431 : q11EdgeS000G008082P04AtanH2 = N3.frac (19130530708709624195020301785993472545301480528847320638044863524195314517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G008082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P04AtanH2_exact : hsum (-q11EdgeS000G008082P04AtanDown ^ 2) 2 4 = q11EdgeS000G008082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G008082P04AtanDown = N3.frac (4955245159) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4955245159 : Int) * (4955245159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24554454585792935281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P04AtanDown ^ 2) = (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) := pow_two q11EdgeS000G008082P04AtanDown
  have hBridge8 : (q11EdgeS000G008082P04AtanDown ^ 2) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P04AtanDown ^ 2)) = N3.frac (-24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P04AtanH2 = N3.frac (19130530708709624195020301785993472545301480528847320638044863524195314517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_32c4d5a9eba00431
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P04AtanH3 = N3.frac (9042469992071895018400191919383418153356558531679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_374b3995314cb38b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-24554454585792935281 : Int) * (9042469992071895018400191919383418153356558531679 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-222032918763724749768292847688401778598708401798178573130724835266799 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P04AtanDown ^ 2)) * q11EdgeS000G008082P04AtanH3) = N3.frac (-222032918763724749768292847688401778598708401798178573130724835266799) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-222032918763724749768292847688401778598708401798178573130724835266799 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19130530708709624195020301785993472545301480528847320638044863524195314517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082P04AtanDown ^ 2)) * q11EdgeS000G008082P04AtanH3)) = N3.frac (19130530708709624195020301785993472545301480528847320638044863524195314517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19130530708709624195020301785993472545301480528847320638044863524195314517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19130530708709624195020301785993472545301480528847320638044863524195314517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082P04AtanDown ^ 2)) * q11EdgeS000G008082P04AtanH3)) = q11EdgeS000G008082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P04AtanDown ^ 2) 2 3 q11EdgeS000G008082P04AtanH3 q11EdgeS000G008082P04AtanH2 q11EdgeS000G008082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cc972dab9652a6b2 : q11EdgeS000G008082P04AtanH1 = N3.frac (9636503019973804408201672105403793300622653363131508771677805465638261801322247724376450557396603) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G008082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P04AtanH1_exact : hsum (-q11EdgeS000G008082P04AtanDown ^ 2) 1 5 = q11EdgeS000G008082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G008082P04AtanDown = N3.frac (4955245159) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4955245159 : Int) * (4955245159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24554454585792935281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P04AtanDown ^ 2) = (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) := pow_two q11EdgeS000G008082P04AtanDown
  have hBridge8 : (q11EdgeS000G008082P04AtanDown ^ 2) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P04AtanDown ^ 2)) = N3.frac (-24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P04AtanH1 = N3.frac (9636503019973804408201672105403793300622653363131508771677805465638261801322247724376450557396603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cc972dab9652a6b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P04AtanH2 = N3.frac (19130530708709624195020301785993472545301480528847320638044863524195314517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_32c4d5a9eba00431
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-24554454585792935281 : Int) * (19130530708709624195020301785993472545301480528847320638044863524195314517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-469739747489127603992232978365653932517431094795717731698663403393602102126632172460420774277 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P04AtanDown ^ 2)) * q11EdgeS000G008082P04AtanH2) = N3.frac (-469739747489127603992232978365653932517431094795717731698663403393602102126632172460420774277) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-469739747489127603992232978365653932517431094795717731698663403393602102126632172460420774277 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636503019973804408201672105403793300622653363131508771677805465638261801322247724376450557396603 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082P04AtanDown ^ 2)) * q11EdgeS000G008082P04AtanH2)) = N3.frac (9636503019973804408201672105403793300622653363131508771677805465638261801322247724376450557396603) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636503019973804408201672105403793300622653363131508771677805465638261801322247724376450557396603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636503019973804408201672105403793300622653363131508771677805465638261801322247724376450557396603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082P04AtanDown ^ 2)) * q11EdgeS000G008082P04AtanH2)) = q11EdgeS000G008082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P04AtanDown ^ 2) 1 4 q11EdgeS000G008082P04AtanH2 q11EdgeS000G008082P04AtanH1 q11EdgeS000G008082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0fbef9faeb57efbf : q11EdgeS000G008082P04AtanH0 = N3.frac (8737552275036669906863539071571403542207220546205730947797577393239024956264264158551563580507952919629708536493411265717) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G008082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P04AtanH0_exact : hsum (-q11EdgeS000G008082P04AtanDown ^ 2) 0 6 = q11EdgeS000G008082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G008082P04AtanDown = N3.frac (4955245159) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4955245159 : Int) * (4955245159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24554454585792935281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P04AtanDown ^ 2) = (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) := pow_two q11EdgeS000G008082P04AtanDown
  have hBridge8 : (q11EdgeS000G008082P04AtanDown ^ 2) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P04AtanDown ^ 2)) = N3.frac (-24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P04AtanH0 = N3.frac (8737552275036669906863539071571403542207220546205730947797577393239024956264264158551563580507952919629708536493411265717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0fbef9faeb57efbf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P04AtanH1 = N3.frac (9636503019973804408201672105403793300622653363131508771677805465638261801322247724376450557396603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cc972dab9652a6b2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-24554454585792935281 : Int) * (9636503019973804408201672105403793300622653363131508771677805465638261801322247724376450557396603 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-236619075769803251460861036444255207262434412686505286636152086506303782957266635664104175325972875569286637028250443 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P04AtanDown ^ 2)) * q11EdgeS000G008082P04AtanH1) = N3.frac (-236619075769803251460861036444255207262434412686505286636152086506303782957266635664104175325972875569286637028250443) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-236619075769803251460861036444255207262434412686505286636152086506303782957266635664104175325972875569286637028250443 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737552275036669906863539071571403542207220546205730947797577393239024956264264158551563580507952919629708536493411265717 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082P04AtanDown ^ 2)) * q11EdgeS000G008082P04AtanH1)) = N3.frac (8737552275036669906863539071571403542207220546205730947797577393239024956264264158551563580507952919629708536493411265717) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737552275036669906863539071571403542207220546205730947797577393239024956264264158551563580507952919629708536493411265717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737552275036669906863539071571403542207220546205730947797577393239024956264264158551563580507952919629708536493411265717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082P04AtanDown ^ 2)) * q11EdgeS000G008082P04AtanH1)) = q11EdgeS000G008082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P04AtanDown ^ 2) 0 5 q11EdgeS000G008082P04AtanH1 q11EdgeS000G008082P04AtanH0 q11EdgeS000G008082P04AtanH1_exact hBridge33
theorem q11EdgeS000G008082P04AtanP0_exact : (q11EdgeS000G008082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G008082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G008082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_73996eb87f0c13e4 : q11EdgeS000G008082P04AtanP1 = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G008082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P04AtanP1_exact : (q11EdgeS000G008082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G008082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G008082P04AtanP1 = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_73996eb87f0c13e4
  have hBridge2 : q11EdgeS000G008082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082P04AtanDown = N3.frac (4955245159) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4955245159 : Int) * (4955245159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24554454585792935281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P04AtanDown ^ 2) = (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) := pow_two q11EdgeS000G008082P04AtanDown
  have hBridge10 : (q11EdgeS000G008082P04AtanDown ^ 2) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (24554454585792935281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24554454585792935281 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P04AtanP0 * (q11EdgeS000G008082P04AtanDown ^ 2)) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24554454585792935281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (24554454585792935281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P04AtanP0 * (q11EdgeS000G008082P04AtanDown ^ 2)) = q11EdgeS000G008082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P04AtanDown ^ 2) 0 q11EdgeS000G008082P04AtanP0 q11EdgeS000G008082P04AtanP1 q11EdgeS000G008082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9e13c1a3f7ebe827 : q11EdgeS000G008082P04AtanP2 = N3.frac (602921240005767708917946173129854548961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G008082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P04AtanP2_exact : (q11EdgeS000G008082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G008082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G008082P04AtanP2 = N3.frac (602921240005767708917946173129854548961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9e13c1a3f7ebe827
  have hBridge2 : q11EdgeS000G008082P04AtanP1 = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_73996eb87f0c13e4
  have hBridge3 : q11EdgeS000G008082P04AtanDown = N3.frac (4955245159) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4955245159 : Int) * (4955245159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24554454585792935281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P04AtanDown ^ 2) = (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) := pow_two q11EdgeS000G008082P04AtanDown
  have hBridge10 : (q11EdgeS000G008082P04AtanDown ^ 2) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24554454585792935281 : Int) * (24554454585792935281 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (602921240005767708917946173129854548961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P04AtanP1 * (q11EdgeS000G008082P04AtanDown ^ 2)) = N3.frac (602921240005767708917946173129854548961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (602921240005767708917946173129854548961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (602921240005767708917946173129854548961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P04AtanP1 * (q11EdgeS000G008082P04AtanDown ^ 2)) = q11EdgeS000G008082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P04AtanDown ^ 2) 1 q11EdgeS000G008082P04AtanP1 q11EdgeS000G008082P04AtanP2 q11EdgeS000G008082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_087c8dd3e67c8bcb : q11EdgeS000G008082P04AtanP3 = N3.frac (14804402206531585869550050659483138684852129302454518793041) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G008082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P04AtanP3_exact : (q11EdgeS000G008082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G008082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G008082P04AtanP3 = N3.frac (14804402206531585869550050659483138684852129302454518793041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_087c8dd3e67c8bcb
  have hBridge2 : q11EdgeS000G008082P04AtanP2 = N3.frac (602921240005767708917946173129854548961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9e13c1a3f7ebe827
  have hBridge3 : q11EdgeS000G008082P04AtanDown = N3.frac (4955245159) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4955245159 : Int) * (4955245159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24554454585792935281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P04AtanDown ^ 2) = (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) := pow_two q11EdgeS000G008082P04AtanDown
  have hBridge10 : (q11EdgeS000G008082P04AtanDown ^ 2) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (602921240005767708917946173129854548961 : Int) * (24554454585792935281 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (14804402206531585869550050659483138684852129302454518793041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P04AtanP2 * (q11EdgeS000G008082P04AtanDown ^ 2)) = N3.frac (14804402206531585869550050659483138684852129302454518793041) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14804402206531585869550050659483138684852129302454518793041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (14804402206531585869550050659483138684852129302454518793041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P04AtanP2 * (q11EdgeS000G008082P04AtanDown ^ 2)) = q11EdgeS000G008082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P04AtanDown ^ 2) 2 q11EdgeS000G008082P04AtanP2 q11EdgeS000G008082P04AtanP3 q11EdgeS000G008082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ae08e23d95f3b366 : q11EdgeS000G008082P04AtanP4 = N3.frac (363514021650092548425567596379575327173699734285502404323644356391864746179521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G008082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P04AtanP4_exact : (q11EdgeS000G008082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G008082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G008082P04AtanP4 = N3.frac (363514021650092548425567596379575327173699734285502404323644356391864746179521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ae08e23d95f3b366
  have hBridge2 : q11EdgeS000G008082P04AtanP3 = N3.frac (14804402206531585869550050659483138684852129302454518793041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_087c8dd3e67c8bcb
  have hBridge3 : q11EdgeS000G008082P04AtanDown = N3.frac (4955245159) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4955245159 : Int) * (4955245159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24554454585792935281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P04AtanDown ^ 2) = (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) := pow_two q11EdgeS000G008082P04AtanDown
  have hBridge10 : (q11EdgeS000G008082P04AtanDown ^ 2) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14804402206531585869550050659483138684852129302454518793041 : Int) * (24554454585792935281 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (363514021650092548425567596379575327173699734285502404323644356391864746179521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P04AtanP3 * (q11EdgeS000G008082P04AtanDown ^ 2)) = N3.frac (363514021650092548425567596379575327173699734285502404323644356391864746179521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (363514021650092548425567596379575327173699734285502404323644356391864746179521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (363514021650092548425567596379575327173699734285502404323644356391864746179521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P04AtanP3 * (q11EdgeS000G008082P04AtanDown ^ 2)) = q11EdgeS000G008082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P04AtanDown ^ 2) 3 q11EdgeS000G008082P04AtanP3 q11EdgeS000G008082P04AtanP4 q11EdgeS000G008082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_831e29678d334418 : q11EdgeS000G008082P04AtanP5 = N3.frac (8925888535906147334267069016711726342292859676653080745488533173914141926207248070179637160580401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G008082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P04AtanP5_exact : (q11EdgeS000G008082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G008082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G008082P04AtanP5 = N3.frac (8925888535906147334267069016711726342292859676653080745488533173914141926207248070179637160580401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_831e29678d334418
  have hBridge2 : q11EdgeS000G008082P04AtanP4 = N3.frac (363514021650092548425567596379575327173699734285502404323644356391864746179521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ae08e23d95f3b366
  have hBridge3 : q11EdgeS000G008082P04AtanDown = N3.frac (4955245159) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4955245159 : Int) * (4955245159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24554454585792935281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P04AtanDown ^ 2) = (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) := pow_two q11EdgeS000G008082P04AtanDown
  have hBridge10 : (q11EdgeS000G008082P04AtanDown ^ 2) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (363514021650092548425567596379575327173699734285502404323644356391864746179521 : Int) * (24554454585792935281 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (8925888535906147334267069016711726342292859676653080745488533173914141926207248070179637160580401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P04AtanP4 * (q11EdgeS000G008082P04AtanDown ^ 2)) = N3.frac (8925888535906147334267069016711726342292859676653080745488533173914141926207248070179637160580401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8925888535906147334267069016711726342292859676653080745488533173914141926207248070179637160580401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (8925888535906147334267069016711726342292859676653080745488533173914141926207248070179637160580401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P04AtanP4 * (q11EdgeS000G008082P04AtanDown ^ 2)) = q11EdgeS000G008082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P04AtanDown ^ 2) 4 q11EdgeS000G008082P04AtanP4 q11EdgeS000G008082P04AtanP5 q11EdgeS000G008082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f0b02f61514d1a8c : q11EdgeS000G008082P04AtanP6 = N3.frac (219170324692757288475972979958033149808590894123376946837436611177580344150835726035185818964014406907991447390027681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G008082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P04AtanP6_exact : (q11EdgeS000G008082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G008082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G008082P04AtanP6 = N3.frac (219170324692757288475972979958033149808590894123376946837436611177580344150835726035185818964014406907991447390027681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f0b02f61514d1a8c
  have hBridge2 : q11EdgeS000G008082P04AtanP5 = N3.frac (8925888535906147334267069016711726342292859676653080745488533173914141926207248070179637160580401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_831e29678d334418
  have hBridge3 : q11EdgeS000G008082P04AtanDown = N3.frac (4955245159) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4955245159 : Int) * (4955245159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24554454585792935281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P04AtanDown ^ 2) = (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanDown) := pow_two q11EdgeS000G008082P04AtanDown
  have hBridge10 : (q11EdgeS000G008082P04AtanDown ^ 2) = N3.frac (24554454585792935281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8925888535906147334267069016711726342292859676653080745488533173914141926207248070179637160580401 : Int) * (24554454585792935281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (219170324692757288475972979958033149808590894123376946837436611177580344150835726035185818964014406907991447390027681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P04AtanP5 * (q11EdgeS000G008082P04AtanDown ^ 2)) = N3.frac (219170324692757288475972979958033149808590894123376946837436611177580344150835726035185818964014406907991447390027681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219170324692757288475972979958033149808590894123376946837436611177580344150835726035185818964014406907991447390027681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (219170324692757288475972979958033149808590894123376946837436611177580344150835726035185818964014406907991447390027681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P04AtanP5 * (q11EdgeS000G008082P04AtanDown ^ 2)) = q11EdgeS000G008082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P04AtanDown ^ 2) 5 q11EdgeS000G008082P04AtanP5 q11EdgeS000G008082P04AtanP6 q11EdgeS000G008082P04AtanP5_exact hBridge19
def q11EdgeS000G008082P04AtanSeries : QI := ⟨((170113173719034913936585741062107997321568634907238136191969787372563176298467136049789865640282331771640842749805632348989265667966572974018382026352836481 : Rat) / (45045 * 2 ^ 507)), ((170113173736200339162291787414382871204333512193465012245793472384820168779409642724644949806066449606690577670716028630584495433960468436739370779345731711 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G008082P04AtanShifted : QI := ⟨((170113173719034913936585741062107997321568634907238136191969787372563176298467136049789865640282331771640842749805632348989265667966572974018382026352836481 : Rat) / (45045 * 2 ^ 507)), ((170113173736200339162291787414382871204333512193465012245793472384820168779409642724644949806066449606690577670716028630584495433960468436739370779345731711 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G008082P04AtanPositive : QI := ⟨((562218556188454355835020218968454878876978692810810107838641508212206455012836617901122487320895945745396723930483549732484987265672619126975125453057887969830717034476221 : Rat) / (859165191650390625 * 2 ^ 507)), ((562218556188781760340179100528002134748274643136168124167324346942622243638248575009952460659129420470030294635106875500903618090817777880138110514674841172064142126337347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G008082P04AtanValue : QI := ⟨((1717198604235 : Rat) / 1099511627776), ((1717198604237 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c4bc2788faa294c9 : q11EdgeS000G008082P04AtanSeries.lo = N3.frac (170113173719034913936585741062107997321568634907238136191969787372563176298467136049789865640282331771640842749805632348989265667966572974018382026352836481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4250442dbb595692 : q11EdgeS000G008082P04AtanSeries.hi = N3.frac (170113173736200339162291787414382871204333512193465012245793472384820168779409642724644949806066449606690577670716028630584495433960468436739370779345731711) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P04AtanSeries_exact : atser q11EdgeS000G008082P04AtanRatio = q11EdgeS000G008082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G008082P04AtanRatio q11EdgeS000G008082P04AtanDown q11EdgeS000G008082P04AtanUp q11EdgeS000G008082P04AtanH0 q11EdgeS000G008082P04AtanP6 q11EdgeS000G008082P04AtanSeries
    q11EdgeS000G008082P04AtanDown_exact q11EdgeS000G008082P04AtanUp_exact q11EdgeS000G008082P04AtanH0_exact q11EdgeS000G008082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P04AtanDown = N3.frac (4955245159) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G008082P04AtanUp = N3.frac (9910490319) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G008082P04AtanH0 = N3.frac (8737552275036669906863539071571403542207220546205730947797577393239024956264264158551563580507952919629708536493411265717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0fbef9faeb57efbf
  have hBridge7 : q11EdgeS000G008082P04AtanP6 = N3.frac (219170324692757288475972979958033149808590894123376946837436611177580344150835726035185818964014406907991447390027681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f0b02f61514d1a8c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (4955245159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4955245159 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G008082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4955245159 : Int) * (8737552275036669906863539071571403542207220546205730947797577393239024956264264158551563580507952919629708536493411265717 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (43296713612384895103466532858011551925357781786431284097130427089775517744408681696359843884192740465995029298039951009840226914003 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanH0) = N3.frac (43296713612384895103466532858011551925357781786431284097130427089775517744408681696359843884192740465995029298039951009840226914003) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4955245159 : Int) * (219170324692757288475972979958033149808590894123376946837436611177580344150835726035185818964014406907991447390027681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1086042690430243716082531596751847788750541804716345164548408127507070289686982697240104793086882785037080778092837851151246279 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanP6) = N3.frac (1086042690430243716082531596751847788750541804716345164548408127507070289686982697240104793086882785037080778092837851151246279) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1086042690430243716082531596751847788750541804716345164548408127507070289686982697240104793086882785037080778092837851151246279 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1086042690430243716082531596751847788750541804716345164548408127507070289686982697240104793086882785037080778092837851151246279 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanP6) / (13 : Rat)) = N3.frac (1086042690430243716082531596751847788750541804716345164548408127507070289686982697240104793086882785037080778092837851151246279) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((43296713612384895103466532858011551925357781786431284097130427089775517744408681696359843884192740465995029298039951009840226914003 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1086042690430243716082531596751847788750541804716345164548408127507070289686982697240104793086882785037080778092837851151246279 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (170113173719034913936585741062107997321568634907238136191969787372563176298467136049789865640282331771640842749805632348989265667966572974018382026352836481 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanH0) - ((q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanP6) / (13 : Rat))) = N3.frac (170113173719034913936585741062107997321568634907238136191969787372563176298467136049789865640282331771640842749805632348989265667966572974018382026352836481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((43296713612384895103466532858011551925357781786431284097130427089775517744408681696359843884192740465995029298039951009840226914003 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1086042690430243716082531596751847788750541804716345164548408127507070289686982697240104793086882785037080778092837851151246279 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (170113173719034913936585748588383842003157587359182101682274963413817882982739126370258189264279439302430934623731848441086965974936365157384690504489549951 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanH0) + ((q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanP6) / (13 : Rat))) = N3.frac (170113173719034913936585748588383842003157587359182101682274963413817882982739126370258189264279439302430934623731848441086965974936365157384690504489549951) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9910490319 : Int) * 549755813888 - (4955245159 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G008082P04AtanUp - q11EdgeS000G008082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((170113173719034913936585748588383842003157587359182101682274963413817882982739126370258189264279439302430934623731848441086965974936365157384690504489549951 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (170113173736200339162291787414382871204333512193465012245793472384820168779409642724644949806066449606690577670716028630584495433960468436739370779345731711 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanH0) + ((q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G008082P04AtanUp - q11EdgeS000G008082P04AtanDown)) = N3.frac (170113173736200339162291787414382871204333512193465012245793472384820168779409642724644949806066449606690577670716028630584495433960468436739370779345731711) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G008082P04AtanSeries.lo = N3.frac (170113173719034913936585741062107997321568634907238136191969787372563176298467136049789865640282331771640842749805632348989265667966572974018382026352836481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4bc2788faa294c9
  have hBridge52 : q11EdgeS000G008082P04AtanSeries.hi = N3.frac (170113173736200339162291787414382871204333512193465012245793472384820168779409642724644949806066449606690577670716028630584495433960468436739370779345731711) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4250442dbb595692
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (170113173719034913936585741062107997321568634907238136191969787372563176298467136049789865640282331771640842749805632348989265667966572974018382026352836481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (170113173719034913936585741062107997321568634907238136191969787372563176298467136049789865640282331771640842749805632348989265667966572974018382026352836481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanH0) - ((q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanP6) / (13 : Rat))) = q11EdgeS000G008082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (170113173736200339162291787414382871204333512193465012245793472384820168779409642724644949806066449606690577670716028630584495433960468436739370779345731711 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (170113173736200339162291787414382871204333512193465012245793472384820168779409642724644949806066449606690577670716028630584495433960468436739370779345731711 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanH0) + ((q11EdgeS000G008082P04AtanDown * q11EdgeS000G008082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G008082P04AtanUp - q11EdgeS000G008082P04AtanDown)) = q11EdgeS000G008082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_889d67fc25415d3a : q11EdgeS000G008082P04AtanShifted.lo = N3.frac (170113173719034913936585741062107997321568634907238136191969787372563176298467136049789865640282331771640842749805632348989265667966572974018382026352836481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f22486a85d55b34a : q11EdgeS000G008082P04AtanShifted.hi = N3.frac (170113173736200339162291787414382871204333512193465012245793472384820168779409642724644949806066449606690577670716028630584495433960468436739370779345731711) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P04AtanShifted_exact : atanS q11EdgeS000G008082P04AtanReduced = q11EdgeS000G008082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G008082P04AtanReduced q11EdgeS000G008082P04AtanRatio q11EdgeS000G008082P04AtanIndex q11EdgeS000G008082P04AtanSeries q11EdgeS000G008082P04AtanShifted
    q11EdgeS000G008082P04AtanIndex_exact q11EdgeS000G008082P04AtanRatio_exact q11EdgeS000G008082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P04AtanSeries.lo = N3.frac (170113173719034913936585741062107997321568634907238136191969787372563176298467136049789865640282331771640842749805632348989265667966572974018382026352836481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4bc2788faa294c9
  have hBridge5 : q11EdgeS000G008082P04AtanSeries.hi = N3.frac (170113173736200339162291787414382871204333512193465012245793472384820168779409642724644949806066449606690577670716028630584495433960468436739370779345731711) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4250442dbb595692
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (170113173719034913936585741062107997321568634907238136191969787372563176298467136049789865640282331771640842749805632348989265667966572974018382026352836481 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (170113173719034913936585741062107997321568634907238136191969787372563176298467136049789865640282331771640842749805632348989265667966572974018382026352836481 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G008082P04AtanSeries.lo) = N3.frac (170113173719034913936585741062107997321568634907238136191969787372563176298467136049789865640282331771640842749805632348989265667966572974018382026352836481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (170113173736200339162291787414382871204333512193465012245793472384820168779409642724644949806066449606690577670716028630584495433960468436739370779345731711 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (170113173736200339162291787414382871204333512193465012245793472384820168779409642724644949806066449606690577670716028630584495433960468436739370779345731711 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G008082P04AtanSeries.hi) = N3.frac (170113173736200339162291787414382871204333512193465012245793472384820168779409642724644949806066449606690577670716028630584495433960468436739370779345731711) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G008082P04AtanShifted.lo = N3.frac (170113173719034913936585741062107997321568634907238136191969787372563176298467136049789865640282331771640842749805632348989265667966572974018382026352836481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_889d67fc25415d3a
  have hBridge17 : q11EdgeS000G008082P04AtanShifted.hi = N3.frac (170113173736200339162291787414382871204333512193465012245793472384820168779409642724644949806066449606690577670716028630584495433960468436739370779345731711) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f22486a85d55b34a
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (170113173719034913936585741062107997321568634907238136191969787372563176298467136049789865640282331771640842749805632348989265667966572974018382026352836481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (170113173719034913936585741062107997321568634907238136191969787372563176298467136049789865640282331771640842749805632348989265667966572974018382026352836481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G008082P04AtanSeries.lo) = q11EdgeS000G008082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (170113173736200339162291787414382871204333512193465012245793472384820168779409642724644949806066449606690577670716028630584495433960468436739370779345731711 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (170113173736200339162291787414382871204333512193465012245793472384820168779409642724644949806066449606690577670716028630584495433960468436739370779345731711 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G008082P04AtanSeries.hi) = q11EdgeS000G008082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G008082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_88c1c90ee3923ba2 : q11EdgeS000G008082P04AtanPositive.lo = N3.frac (562218556188454355835020218968454878876978692810810107838641508212206455012836617901122487320895945745396723930483549732484987265672619126975125453057887969830717034476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_940313fbbad93419 : q11EdgeS000G008082P04AtanPositive.hi = N3.frac (562218556188781760340179100528002134748274643136168124167324346942622243638248575009952460659129420470030294635106875500903618090817777880138110514674841172064142126337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P04AtanPositive_exact : atanP q11EdgeS000G008082P04AtanMagnitude = q11EdgeS000G008082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G008082P04AtanMagnitude q11EdgeS000G008082P04AtanReduced q11EdgeS000G008082P04AtanShifted q11EdgeS000G008082P04AtanPositive
    q11EdgeS000G008082P04AtanReduced_exact q11EdgeS000G008082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P04AtanMagnitude = N3.frac (8281808689389420276379) (74648400950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt7 : (1 : Int) * 74648400950000000000 < (8281808689389420276379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8207160288439420276378 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G008082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G008082P04AtanShifted.lo = N3.frac (170113173719034913936585741062107997321568634907238136191969787372563176298467136049789865640282331771640842749805632348989265667966572974018382026352836481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_889d67fc25415d3a
  have hBridge24 : q11EdgeS000G008082P04AtanShifted.hi = N3.frac (170113173736200339162291787414382871204333512193465012245793472384820168779409642724644949806066449606690577670716028630584495433960468436739370779345731711) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f22486a85d55b34a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (170113173736200339162291787414382871204333512193465012245793472384820168779409642724644949806066449606690577670716028630584495433960468436739370779345731711 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (562218556188454355835020218968454878876978692810810107838641508212206455012836617901122487320895945745396723930483549732484987265672619126975125453057887969830717034476221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082P04AtanShifted.hi) = N3.frac (562218556188454355835020218968454878876978692810810107838641508212206455012836617901122487320895945745396723930483549732484987265672619126975125453057887969830717034476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (170113173719034913936585741062107997321568634907238136191969787372563176298467136049789865640282331771640842749805632348989265667966572974018382026352836481 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (562218556188781760340179100528002134748274643136168124167324346942622243638248575009952460659129420470030294635106875500903618090817777880138110514674841172064142126337347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082P04AtanShifted.lo) = N3.frac (562218556188781760340179100528002134748274643136168124167324346942622243638248575009952460659129420470030294635106875500903618090817777880138110514674841172064142126337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G008082P04AtanPositive.lo = N3.frac (562218556188454355835020218968454878876978692810810107838641508212206455012836617901122487320895945745396723930483549732484987265672619126975125453057887969830717034476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88c1c90ee3923ba2
  have hBridge46 : q11EdgeS000G008082P04AtanPositive.hi = N3.frac (562218556188781760340179100528002134748274643136168124167324346942622243638248575009952460659129420470030294635106875500903618090817777880138110514674841172064142126337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_940313fbbad93419
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (562218556188454355835020218968454878876978692810810107838641508212206455012836617901122487320895945745396723930483549732484987265672619126975125453057887969830717034476221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (562218556188454355835020218968454878876978692810810107838641508212206455012836617901122487320895945745396723930483549732484987265672619126975125453057887969830717034476221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082P04AtanShifted.hi) = q11EdgeS000G008082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (562218556188781760340179100528002134748274643136168124167324346942622243638248575009952460659129420470030294635106875500903618090817777880138110514674841172064142126337347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (562218556188781760340179100528002134748274643136168124167324346942622243638248575009952460659129420470030294635106875500903618090817777880138110514674841172064142126337347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082P04AtanShifted.lo) = q11EdgeS000G008082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G008082P04AtanValue_exact : atanI q11EdgeS000G008082P04AtanArgument = q11EdgeS000G008082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G008082P04AtanArgument q11EdgeS000G008082P04AtanMagnitude q11EdgeS000G008082P04AtanPositive q11EdgeS000G008082P04AtanValue
    q11EdgeS000G008082P04AtanMagnitude_exact q11EdgeS000G008082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P04AtanArgument = N3.frac (8281808689389420276379) (74648400950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt7 : (0 : Int) * 74648400950000000000 ≤ (8281808689389420276379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281808689389420276379 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G008082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082P04AtanPositive.lo = N3.frac (562218556188454355835020218968454878876978692810810107838641508212206455012836617901122487320895945745396723930483549732484987265672619126975125453057887969830717034476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88c1c90ee3923ba2
  have hBridge10 : q11EdgeS000G008082P04AtanPositive.hi = N3.frac (562218556188781760340179100528002134748274643136168124167324346942622243638248575009952460659129420470030294635106875500903618090817777880138110514674841172064142126337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_940313fbbad93419
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1717198604235 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (562218556188454355835020218968454878876978692810810107838641508212206455012836617901122487320895945745396723930483549732484987265672619126975125453057887969830717034476221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 221585432365909043399035611763500234353254151112446898999480174978219919687951080416978297960771345724537080591661113260708550392036169504588157527747665742201263275114496 rfl
  have hInt13 : (562218556188454355835020218968454878876978692810810107838641508212206455012836617901122487320895945745396723930483549732484987265672619126975125453057887969830717034476221 : Int) * 1099511627776 < ((1717198604235 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 138399626063489663961179549109544696827406593428592782256073681652371747448397956020318824375215843628152593935990115739804612013016094973163755375727534257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G008082P04AtanPositive.lo) = N3.frac (1717198604235) 1099511627776 := root129_rdn_cert (1717198604235 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1717198604237 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (562218556188781760340179100528002134748274643136168124167324346942622243638248575009952460659129420470030294635106875500903618090817777880138110514674841172064142126337347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 221585434344947989080213227533038800043822750091862668259887311165074731855140811919449586439194846947427610636704676220758920163152198756464118609561407210190240871350271 rfl
  have hInt17 : (562218556188781760340179100528002134748274643136168124167324346942622243638248575009952460659129420470030294635106875500903618090817777880138110514674841172064142126337347 : Int) * 1099511627776 ≤ (1717198604237 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 138399624084450718280001933340006131136837994449177012995666545465516935281208224517847535896792342405262063890946552779754242241900065721287794293913792789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G008082P04AtanPositive.hi) = N3.frac (1717198604237) 1099511627776 := root129_rup_cert (1717198604237 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G008082P04AtanValue.lo = N3.frac (1717198604235) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G008082P04AtanValue.hi = N3.frac (1717198604237) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717198604235 : Int) * 1099511627776 = (1717198604235 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G008082P04AtanPositive.lo) = q11EdgeS000G008082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717198604237 : Int) * 1099511627776 = (1717198604237 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G008082P04AtanPositive.hi) = q11EdgeS000G008082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G008082P04 : EV := ⟨⟨((-876503226103 : Rat) / 1099511627776), ((-876503224869 : Rat) / 1099511627776)⟩, ⟨((1109674611027 : Rat) / 2199023255552), ((277418653129 : Rat) / 549755813888)⟩, ⟨((1717198604235 : Rat) / 1099511627776), ((1717198604237 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G008082P04AtU_exact : edge q11EdgeS000G008082P04U q11EdgeS000G008082Y = q11EdgeS000G008082P04 := by
  refine q11Edge082_exact q11EdgeS000G008082P04U q11EdgeS000G008082Y q11EdgeS000G008082P04LogArgument q11EdgeS000G008082P04AtanArgument q11EdgeS000G008082P04LogValue q11EdgeS000G008082P04AtanValue q11EdgeS000G008082P04
    q11EdgeS000G008082P04LogArgument_exact q11EdgeS000G008082P04AtanArgument_exact q11EdgeS000G008082P04LogValue_exact q11EdgeS000G008082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P04U = N3.frac (8281808689389420276379) (5000212520118395605000) := rfl
  have hBridge5 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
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
  have hInt17 : 0 < (5000212520118395605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000212520118395604999 rfl
  have hInt18 : (0 : Int) * 5000212520118395605000 ≤ (8281808689389420276379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281808689389420276379 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G008082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000042504023679121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000042504023679120 rfl
  have hInt22 : (0 : Int) * 1000042504023679121 ≤ (14929680190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14929680190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G008082P04LogValue.lo = N3.frac (1109674611027) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G008082P04LogValue.hi = N3.frac (277418653129) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1109674611027 : Int) * (2199023255552 : Int) = (1109674611027 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P04LogValue.lo) = N3.frac (1109674611027) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (277418653129 : Int) * (549755813888 : Int) = (277418653129 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P04LogValue.hi) = N3.frac (277418653129) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G008082P04AtanValue.lo = N3.frac (1717198604235) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G008082P04AtanValue.hi = N3.frac (1717198604237) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1109674611027 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089348644525 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1089348644525) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (439823344577704983991605945958400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8281808689389420276379 : Int) * (-1089348644525 : Int) * (439823344577704983991605945958400 : Int) = (-360871082800069269117960581006999 : Int) * 5000212520118395605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P04LogValue.lo) - (1 : Rat))) = N3.frac (-360871082800069269117960581006999) (439823344577704983991605945958400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14929680190000000 : Int) * (1717198604235 : Int) * (8590299698783300468586053632 : Int) = (200290827999554137536328125 : Int) * 1000042504023679121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G008082Y * q11EdgeS000G008082P04AtanValue.lo) = N3.frac (200290827999554137536328125) (8590299698783300468586053632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (439823344577704983991605945958400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (439823344577704983991605945958400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-360871082800069269117960581006999 : Int) * 8590299698783300468586053632 + (200290827999554137536328125 : Int) * 439823344577704983991605945958400) * (439823344577704983991605945958400 : Int) = (-350616192406492097276100581006999 : Int) * 439823344577704983991605945958400 * 8590299698783300468586053632 := rfl
  have hBridge57 : ((q11EdgeS000G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P04AtanValue.lo)) = N3.frac (-350616192406492097276100581006999) (439823344577704983991605945958400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((277418653129 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-272337160759 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P04LogValue.hi) - (1 : Rat)) = N3.frac (-272337160759) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748895903610656149947537162240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8281808689389420276379 : Int) * (-272337160759 : Int) * (2748895903610656149947537162240000 : Int) = (-2255444264417529647362041933411661 : Int) * 5000212520118395605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2255444264417529647362041933411661) (2748895903610656149947537162240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14929680190000000 : Int) * (1717198604237 : Int) * (8590299698783300468586053632 : Int) = (200290827999787413789296875 : Int) * 1000042504023679121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G008082Y * q11EdgeS000G008082P04AtanValue.hi) = N3.frac (200290827999787413789296875) (8590299698783300468586053632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748895903610656149947537162240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (161699759035920949996913950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2255444264417529647362041933411661 : Int) * 8590299698783300468586053632 + (200290827999787413789296875 : Int) * 2748895903610656149947537162240000) * (161699759035920949996913950720000 : Int) = (-128903011732799863232321584318333 : Int) * 2748895903610656149947537162240000 * 8590299698783300468586053632 := rfl
  have hBridge77 : ((q11EdgeS000G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P04AtanValue.hi)) = N3.frac (-128903011732799863232321584318333) (161699759035920949996913950720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (439823344577704983991605945958400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-876503226103 : Int) * 439823344577704983991605945958400 ≤ (-350616192406492097276100581006999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284494090299096379549854493310976 rfl
  have hInt80 : (-350616192406492097276100581006999 : Int) * 1099511627776 < ((-876503226103 : Int)+1) * 439823344577704983991605945958400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155329254278608604441751452647423 rfl
  have hBridge81 : (rdn ((q11EdgeS000G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P04AtanValue.lo))) = N3.frac (-876503226103) 1099511627776 := root129_rdn_cert (-876503226103 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (161699759035920949996913950720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-876503224869 : Int)-1) * 161699759035920949996913950720000 < (-128903011732799863232321584318333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127030850089016324622706217582591 rfl
  have hInt84 : (-128903011732799863232321584318333 : Int) * 1099511627776 ≤ (-876503224869 : Int) * 161699759035920949996913950720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34668908946904625374207733137408 rfl
  have hBridge85 : (rup ((q11EdgeS000G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P04AtanValue.hi))) = N3.frac (-876503224869) 1099511627776 := root129_rup_cert (-876503224869 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G008082P04.g.lo = N3.frac (-876503226103) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-876503226103 : Int) * 1099511627776 = (-876503226103 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P04AtanValue.lo))) = q11EdgeS000G008082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G008082P04.g.hi = N3.frac (-876503224869) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-876503224869 : Int) * 1099511627776 = (-876503224869 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P04AtanValue.hi))) = q11EdgeS000G008082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G008082P04.l.lo = N3.frac (1109674611027) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1109674611027 : Int) * 2199023255552 = (1109674611027 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P04LogValue.lo) = q11EdgeS000G008082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G008082P04.l.hi = N3.frac (277418653129) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (277418653129 : Int) * 549755813888 = (277418653129 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P04LogValue.hi) = q11EdgeS000G008082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G008082P04.a.lo = N3.frac (1717198604235) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1717198604235 : Int) * 1099511627776 = (1717198604235 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G008082P04AtanValue.lo = q11EdgeS000G008082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G008082P04.a.hi = N3.frac (1717198604237) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1717198604237 : Int) * 1099511627776 = (1717198604237 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G008082P04AtanValue.hi = q11EdgeS000G008082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G008082P04_exact : edge (q11EdgeS000G008082X - pinnedEdge 4) q11EdgeS000G008082Y = q11EdgeS000G008082P04 := by
  rw [q11EdgeS000G008082P04U_exact]
  exact q11EdgeS000G008082P04AtU_exact

end Li2Lean.P0.Q11Data
end
