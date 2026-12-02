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
def q11EdgeS000G008082P08U : Rat := ((5781702429330222473879 : Rat) / 5000212520118395605000)
def q11EdgeS000G008082P08LogArgument : Rat := ((33433655365087388160684753586436766837306641 : Rat) / 25002125246348756772881966719283316025000000)
def q11EdgeS000G008082P08AtanArgument : Rat := ((5781702429330222473879 : Rat) / 74648400950000000000)
theorem q11EdgeS000G008082P08U_exact : q11EdgeS000G008082X - pinnedEdge 8 = q11EdgeS000G008082P08U := by
  have hBridge1 : q11EdgeS000G008082X = N3.frac (12031968079478216980129) (5000212520118395605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031968079478216980129 : Int) * 32 - (40 : Int) * 5000212520118395605000) * (5000212520118395605000 : Int) = (5781702429330222473879 : Int) * 5000212520118395605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G008082X - pinnedEdge 8) = N3.frac (5781702429330222473879) (5000212520118395605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G008082P08U = N3.frac (5781702429330222473879) (5000212520118395605000) := rfl
  have hInt9 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5781702429330222473879 : Int) * 5000212520118395605000 = (5781702429330222473879 : Int) * 5000212520118395605000 := rfl
  have hBridge12 : (q11EdgeS000G008082X - pinnedEdge 8) = q11EdgeS000G008082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G008082P08LogArgument_exact : q11EdgeS000G008082P08U ^ 2 + q11EdgeS000G008082Y ^ 2 = q11EdgeS000G008082P08LogArgument := by
  have hBridge1 : q11EdgeS000G008082P08U = N3.frac (5781702429330222473879) (5000212520118395605000) := rfl
  have hInt2 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5781702429330222473879 : Int) * (5781702429330222473879 : Int) * (25002125246348756772881966719283316025000000 : Int) = (33428082981322996199782253586436766837306641 : Int) * 5000212520118395605000 * 5000212520118395605000 := rfl
  have hBridge6 : (q11EdgeS000G008082P08U * q11EdgeS000G008082P08U) = N3.frac (33428082981322996199782253586436766837306641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P08U ^ 2) = (q11EdgeS000G008082P08U * q11EdgeS000G008082P08U) := pow_two q11EdgeS000G008082P08U
  have hBridge8 : (q11EdgeS000G008082P08U ^ 2) = N3.frac (33428082981322996199782253586436766837306641) (25002125246348756772881966719283316025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33428082981322996199782253586436766837306641 : Int) * 1000085009853950270915278668771332641 + (222895350575678436100000000000000 : Int) * 25002125246348756772881966719283316025000000) * (25002125246348756772881966719283316025000000 : Int) = (33433655365087388160684753586436766837306641 : Int) * 25002125246348756772881966719283316025000000 * 1000085009853950270915278668771332641 := rfl
  have hBridge21 : ((q11EdgeS000G008082P08U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = N3.frac (33433655365087388160684753586436766837306641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G008082P08LogArgument = N3.frac (33433655365087388160684753586436766837306641) (25002125246348756772881966719283316025000000) := rfl
  have hInt23 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33433655365087388160684753586436766837306641 : Int) * 25002125246348756772881966719283316025000000 = (33433655365087388160684753586436766837306641 : Int) * 25002125246348756772881966719283316025000000 := rfl
  have hBridge26 : ((q11EdgeS000G008082P08U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = q11EdgeS000G008082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G008082P08AtanArgument_exact : q11EdgeS000G008082P08U / q11EdgeS000G008082Y = q11EdgeS000G008082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G008082P08U = N3.frac (5781702429330222473879) (5000212520118395605000) := rfl
  have hBridge2 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14929680190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5781702429330222473879 : Int) * 1000042504023679121 * (74648400950000000000 : Int) = (5781702429330222473879 : Int) * 5000212520118395605000 * (14929680190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G008082P08U / q11EdgeS000G008082Y) = N3.frac (5781702429330222473879) (74648400950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G008082P08AtanArgument = N3.frac (5781702429330222473879) (74648400950000000000) := rfl
  have hInt10 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5781702429330222473879 : Int) * 74648400950000000000 = (5781702429330222473879 : Int) * 74648400950000000000 := rfl
  have hBridge13 : (q11EdgeS000G008082P08U / q11EdgeS000G008082Y) = q11EdgeS000G008082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G008082P08LogK : Int := 1
def q11EdgeS000G008082P08LogDown : Rat := ((735151361549 : Rat) / 1099511627776)
def q11EdgeS000G008082P08LogUp : Rat := ((367575680775 : Rat) / 549755813888)
def q11EdgeS000G008082P08LogY : Rat := ((-364360266227 : Rat) / 1834662989325)
theorem q11EdgeS000G008082P08LogK_exact : logRed q11EdgeS000G008082P08LogArgument = q11EdgeS000G008082P08LogK := by
  have hBridge1 : q11EdgeS000G008082P08LogArgument = N3.frac (33433655365087388160684753586436766837306641) (25002125246348756772881966719283316025000000) := rfl
  have hInt2 : (25002125246348756772881966719283316025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6994043120956315459213588871340166602401039 : Int) * 33433655365087388160684753586436766837306641 + (9352662024151826881951463862571511380254020 : Int) * 25002125246348756772881966719283316025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G008082P08LogArgument.num = (33433655365087388160684753586436766837306641 : Int) ∧ q11EdgeS000G008082P08LogArgument.den = (25002125246348756772881966719283316025000000 : Nat) := N3.canonical hInt2 (-6994043120956315459213588871340166602401039) (9352662024151826881951463862571511380254020) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33433655365087388160684753586436766837306641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33433655365087388160684753586436766837306641 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33433655365087388160684753586436766837306641 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25002125246348756772881966719283316025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25002125246348756772881966719283316025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25002125246348756772881966719283316025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33433655365087388160684753586436766837306641 : Int) * 1 * (25002125246348756772881966719283316025000000 : Int) = (33433655365087388160684753586436766837306641 : Int) * 25002125246348756772881966719283316025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G008082P08LogArgument / pow2z (0 : Int)) = N3.frac (33433655365087388160684753586436766837306641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25002125246348756772881966719283316025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25002125246348756772881966719283316024999999 rfl
  have hInt41 : (4 : Int) * 25002125246348756772881966719283316025000000 < (33433655365087388160684753586436766837306641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292465109867137390526393882177036411919922 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G008082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G008082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G008082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33433655365087388160684753586436766837306641 : Int) - (Nat.log2 25002125246348756772881966719283316025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G008082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G008082P08LogDown_exact : rdn (q11EdgeS000G008082P08LogArgument / pow2z q11EdgeS000G008082P08LogK) = q11EdgeS000G008082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G008082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G008082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P08LogArgument = N3.frac (33433655365087388160684753586436766837306641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50004250492697513545763933438566632050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33433655365087388160684753586436766837306641 : Int) * 1 * (50004250492697513545763933438566632050000000 : Int) = (33433655365087388160684753586436766837306641 : Int) * 25002125246348756772881966719283316025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P08LogArgument / pow2z q11EdgeS000G008082P08LogK) = N3.frac (33433655365087388160684753586436766837306641) (50004250492697513545763933438566632050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50004250492697513545763933438566632050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735151361549 : Int) * 50004250492697513545763933438566632050000000 ≤ (33433655365087388160684753586436766837306641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25198552067617673908474522464799164114860416 rfl
  have hInt18 : (33433655365087388160684753586436766837306641 : Int) * 1099511627776 < ((735151361549 : Int)+1) * 50004250492697513545763933438566632050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24805698425079839637289410973767467935139583 rfl
  have hBridge19 : (rdn (q11EdgeS000G008082P08LogArgument / pow2z q11EdgeS000G008082P08LogK)) = N3.frac (735151361549) 1099511627776 := root129_rdn_cert (735151361549 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082P08LogDown = N3.frac (735151361549) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735151361549 : Int) * 1099511627776 = (735151361549 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G008082P08LogArgument / pow2z q11EdgeS000G008082P08LogK)) = q11EdgeS000G008082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082P08LogUp_exact : rup (q11EdgeS000G008082P08LogArgument / pow2z q11EdgeS000G008082P08LogK) = q11EdgeS000G008082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G008082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G008082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P08LogArgument = N3.frac (33433655365087388160684753586436766837306641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50004250492697513545763933438566632050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33433655365087388160684753586436766837306641 : Int) * 1 * (50004250492697513545763933438566632050000000 : Int) = (33433655365087388160684753586436766837306641 : Int) * 25002125246348756772881966719283316025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P08LogArgument / pow2z q11EdgeS000G008082P08LogK) = N3.frac (33433655365087388160684753586436766837306641) (50004250492697513545763933438566632050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50004250492697513545763933438566632050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735151361550 : Int)-1) * 50004250492697513545763933438566632050000000 < (33433655365087388160684753586436766837306641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25198552067617673908474522464799164114860415 rfl
  have hInt18 : (33433655365087388160684753586436766837306641 : Int) * 1099511627776 ≤ (735151361550 : Int) * 50004250492697513545763933438566632050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24805698425079839637289410973767467935139584 rfl
  have hBridge19 : (rup (q11EdgeS000G008082P08LogArgument / pow2z q11EdgeS000G008082P08LogK)) = N3.frac (735151361550) 1099511627776 := root129_rup_cert (735151361550 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082P08LogUp = N3.frac (367575680775) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735151361550 : Int) * 549755813888 = (367575680775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G008082P08LogArgument / pow2z q11EdgeS000G008082P08LogK)) = q11EdgeS000G008082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082P08LogY_exact : logCoordinate q11EdgeS000G008082P08LogDown = q11EdgeS000G008082P08LogY := by
  have hBridge1 : q11EdgeS000G008082P08LogDown = N3.frac (735151361549) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((735151361549 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364360266227 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G008082P08LogDown - (1 : Rat)) = N3.frac (-364360266227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((735151361549 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834662989325 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G008082P08LogDown + (1 : Rat)) = N3.frac (1834662989325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364360266227 : Int) * 1099511627776 * (1834662989325 : Int) = (-364360266227 : Int) * 1099511627776 * (1834662989325 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G008082P08LogDown - (1 : Rat)) / (q11EdgeS000G008082P08LogDown + (1 : Rat))) = N3.frac (-364360266227) (1834662989325) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G008082P08LogDown = ((q11EdgeS000G008082P08LogDown - (1 : Rat)) / (q11EdgeS000G008082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G008082P08LogDown = N3.frac (-364360266227) (1834662989325) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G008082P08LogY = N3.frac (-364360266227) (1834662989325) := rfl
  have hInt23 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364360266227 : Int) * 1834662989325 = (-364360266227 : Int) * 1834662989325 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G008082P08LogDown = q11EdgeS000G008082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G008082P08LogH0 : Rat := ((11239375270767673619459871778218249018229935493810329998954775714433709711183841253743490035230240775842566251490924388089556 : Rat) / 11090023608420786298117709797049345620367879626562623816879072202011156224911552406801315711470873359874689864253997802734375)
def q11EdgeS000G008082P08LogH1 : Rat := ((1124988387109912288135937931101332100076854497459769473409303624789526611120924244897078074231493989 : Rat) / 3294730305456514745756858561273312142950023052087947477807019584618732109171020930379650726318359375)
def q11EdgeS000G008082P08LogH2 : Rat := ((201455811696212267319381213351789044879089092481625733260014476628861075616 : Rat) / 978829997931750183605301045011333432557543325359749408224126343689208984375)
def q11EdgeS000G008082P08LogH3 : Rat := ((42858395064698536800134889289204444090944850959629 : Rat) / 290800179688247805951443942100138648187013874609375)
def q11EdgeS000G008082P08LogH4 : Rat := ((1415581361512351427957468 : Rat) / 12341957042796131901170625)
def q11EdgeS000G008082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082P08LogP1 : Rat := ((132758403605010316815529 : Rat) / 3365988284398945063955625)
def q11EdgeS000G008082P08LogP2 : Rat := ((17624793727750816283944834733600772659415549841 : Rat) / 11329877130710953478627686055849557721571969140625)
def q11EdgeS000G008082P08LogP3 : Rat := ((2339839479163797188837780532538074659802897720233930633777663702280889 : Rat) / 38136233685652604556050690065376627242501688001029197723017909494384765625)
def q11EdgeS000G008082P08LogP4 : Rat := ((310633353945764514792364473145873958875396147989784554021907831734440087153021876108355125281 : Rat) / 128366115797007068016500982906752421153897002029400551083390373426703848409260555729077301025390625)
def q11EdgeS000G008082P08LogP5 : Rat := ((41239188176309829482101528514933106088846192975031329634190973728931521827076898214282576844216048430248145761288649 : Rat) / 432078841886524141485105576508416063131216089346595733125158657221213878892657885979272040706657403631481423282623291015625)
def q11EdgeS000G008082P08LogP6 : Rat := ((5474848788253509699010543552611621854796263373924218559953099631884274379453060142264193301600035630179490569222304648990693163261054630321 : Rat) / 1454372319726704438932315486784000086385583094299888533344434384816766067468723655484765839443623594688223370644432084884266461701452732086181640625)
theorem q11EdgeS000G008082P08LogH6_exact : hsum (q11EdgeS000G008082P08LogY ^ 2) 6 0 = q11EdgeS000G008082P08LogH6 := by
  have hBridge1 : q11EdgeS000G008082P08LogY = N3.frac (-364360266227) (1834662989325) := rfl
  have hInt2 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364360266227 : Int) * (-364360266227 : Int) * (3365988284398945063955625 : Int) = (132758403605010316815529 : Int) * 1834662989325 * 1834662989325 := rfl
  have hBridge6 : (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) = N3.frac (132758403605010316815529) (3365988284398945063955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P08LogY ^ 2) = (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) := pow_two q11EdgeS000G008082P08LogY
  have hBridge8 : (q11EdgeS000G008082P08LogY ^ 2) = N3.frac (132758403605010316815529) (3365988284398945063955625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G008082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G008082P08LogH5_exact : hsum (q11EdgeS000G008082P08LogY ^ 2) 5 1 = q11EdgeS000G008082P08LogH5 := by
  have hBridge1 : q11EdgeS000G008082P08LogY = N3.frac (-364360266227) (1834662989325) := rfl
  have hInt2 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364360266227 : Int) * (-364360266227 : Int) * (3365988284398945063955625 : Int) = (132758403605010316815529 : Int) * 1834662989325 * 1834662989325 := rfl
  have hBridge6 : (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) = N3.frac (132758403605010316815529) (3365988284398945063955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P08LogY ^ 2) = (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) := pow_two q11EdgeS000G008082P08LogY
  have hBridge8 : (q11EdgeS000G008082P08LogY ^ 2) = N3.frac (132758403605010316815529) (3365988284398945063955625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132758403605010316815529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3365988284398945063955625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G008082P08LogY ^ 2) * q11EdgeS000G008082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082P08LogY ^ 2) * q11EdgeS000G008082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082P08LogY ^ 2) * q11EdgeS000G008082P08LogH6)) = q11EdgeS000G008082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P08LogY ^ 2) 5 0 q11EdgeS000G008082P08LogH6 q11EdgeS000G008082P08LogH5 q11EdgeS000G008082P08LogH6_exact hBridge32
theorem q11EdgeS000G008082P08LogH4_exact : hsum (q11EdgeS000G008082P08LogY ^ 2) 4 2 = q11EdgeS000G008082P08LogH4 := by
  have hBridge1 : q11EdgeS000G008082P08LogY = N3.frac (-364360266227) (1834662989325) := rfl
  have hInt2 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364360266227 : Int) * (-364360266227 : Int) * (3365988284398945063955625 : Int) = (132758403605010316815529 : Int) * 1834662989325 * 1834662989325 := rfl
  have hBridge6 : (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) = N3.frac (132758403605010316815529) (3365988284398945063955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P08LogY ^ 2) = (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) := pow_two q11EdgeS000G008082P08LogY
  have hBridge8 : (q11EdgeS000G008082P08LogY ^ 2) = N3.frac (132758403605010316815529) (3365988284398945063955625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P08LogH4 = N3.frac (1415581361512351427957468) (12341957042796131901170625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37025871128388395703511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132758403605010316815529 : Int) * (1 : Int) * (37025871128388395703511875 : Int) = (132758403605010316815529 : Int) * 3365988284398945063955625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G008082P08LogY ^ 2) * q11EdgeS000G008082P08LogH5) = N3.frac (132758403605010316815529) (37025871128388395703511875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37025871128388395703511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12341957042796131901170625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37025871128388395703511875 + (132758403605010316815529 : Int) * 9) * (12341957042796131901170625 : Int) = (1415581361512351427957468 : Int) * 9 * 37025871128388395703511875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082P08LogY ^ 2) * q11EdgeS000G008082P08LogH5)) = N3.frac (1415581361512351427957468) (12341957042796131901170625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12341957042796131901170625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12341957042796131901170625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1415581361512351427957468 : Int) * 12341957042796131901170625 = (1415581361512351427957468 : Int) * 12341957042796131901170625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082P08LogY ^ 2) * q11EdgeS000G008082P08LogH5)) = q11EdgeS000G008082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P08LogY ^ 2) 4 1 q11EdgeS000G008082P08LogH5 q11EdgeS000G008082P08LogH4 q11EdgeS000G008082P08LogH5_exact hBridge32
theorem q11EdgeS000G008082P08LogH3_exact : hsum (q11EdgeS000G008082P08LogY ^ 2) 3 3 = q11EdgeS000G008082P08LogH3 := by
  have hBridge1 : q11EdgeS000G008082P08LogY = N3.frac (-364360266227) (1834662989325) := rfl
  have hInt2 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364360266227 : Int) * (-364360266227 : Int) * (3365988284398945063955625 : Int) = (132758403605010316815529 : Int) * 1834662989325 * 1834662989325 := rfl
  have hBridge6 : (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) = N3.frac (132758403605010316815529) (3365988284398945063955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P08LogY ^ 2) = (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) := pow_two q11EdgeS000G008082P08LogY
  have hBridge8 : (q11EdgeS000G008082P08LogY ^ 2) = N3.frac (132758403605010316815529) (3365988284398945063955625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P08LogH3 = N3.frac (42858395064698536800134889289204444090944850959629) (290800179688247805951443942100138648187013874609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P08LogH4 = N3.frac (1415581361512351427957468) (12341957042796131901170625) := rfl
  have hInt19 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12341957042796131901170625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41542882812606829421634848871448378312430553515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132758403605010316815529 : Int) * (1415581361512351427957468 : Int) * (41542882812606829421634848871448378312430553515625 : Int) = (187930321727386768357148631108009396930613920572 : Int) * 3365988284398945063955625 * 12341957042796131901170625 := rfl
  have hBridge23 : ((q11EdgeS000G008082P08LogY ^ 2) * q11EdgeS000G008082P08LogH4) = N3.frac (187930321727386768357148631108009396930613920572) (41542882812606829421634848871448378312430553515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41542882812606829421634848871448378312430553515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (290800179688247805951443942100138648187013874609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41542882812606829421634848871448378312430553515625 + (187930321727386768357148631108009396930613920572 : Int) * 7) * (290800179688247805951443942100138648187013874609375 : Int) = (42858395064698536800134889289204444090944850959629 : Int) * 7 * 41542882812606829421634848871448378312430553515625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082P08LogY ^ 2) * q11EdgeS000G008082P08LogH4)) = N3.frac (42858395064698536800134889289204444090944850959629) (290800179688247805951443942100138648187013874609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (290800179688247805951443942100138648187013874609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (290800179688247805951443942100138648187013874609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42858395064698536800134889289204444090944850959629 : Int) * 290800179688247805951443942100138648187013874609375 = (42858395064698536800134889289204444090944850959629 : Int) * 290800179688247805951443942100138648187013874609375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082P08LogY ^ 2) * q11EdgeS000G008082P08LogH4)) = q11EdgeS000G008082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P08LogY ^ 2) 3 2 q11EdgeS000G008082P08LogH4 q11EdgeS000G008082P08LogH3 q11EdgeS000G008082P08LogH4_exact hBridge32
theorem q11EdgeS000G008082P08LogH2_exact : hsum (q11EdgeS000G008082P08LogY ^ 2) 2 4 = q11EdgeS000G008082P08LogH2 := by
  have hBridge1 : q11EdgeS000G008082P08LogY = N3.frac (-364360266227) (1834662989325) := rfl
  have hInt2 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364360266227 : Int) * (-364360266227 : Int) * (3365988284398945063955625 : Int) = (132758403605010316815529 : Int) * 1834662989325 * 1834662989325 := rfl
  have hBridge6 : (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) = N3.frac (132758403605010316815529) (3365988284398945063955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P08LogY ^ 2) = (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) := pow_two q11EdgeS000G008082P08LogY
  have hBridge8 : (q11EdgeS000G008082P08LogY ^ 2) = N3.frac (132758403605010316815529) (3365988284398945063955625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P08LogH2 = N3.frac (201455811696212267319381213351789044879089092481625733260014476628861075616) (978829997931750183605301045011333432557543325359749408224126343689208984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P08LogH3 = N3.frac (42858395064698536800134889289204444090944850959629) (290800179688247805951443942100138648187013874609375) := rfl
  have hInt19 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (290800179688247805951443942100138648187013874609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (978829997931750183605301045011333432557543325359749408224126343689208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132758403605010316815529 : Int) * (42858395064698536800134889289204444090944850959629 : Int) * (978829997931750183605301045011333432557543325359749408224126343689208984375 : Int) = (5689812109862230598321004349522358367580427409675851615189207891019278741 : Int) * 3365988284398945063955625 * 290800179688247805951443942100138648187013874609375 := rfl
  have hBridge23 : ((q11EdgeS000G008082P08LogY ^ 2) * q11EdgeS000G008082P08LogH3) = N3.frac (5689812109862230598321004349522358367580427409675851615189207891019278741) (978829997931750183605301045011333432557543325359749408224126343689208984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (978829997931750183605301045011333432557543325359749408224126343689208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (978829997931750183605301045011333432557543325359749408224126343689208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 978829997931750183605301045011333432557543325359749408224126343689208984375 + (5689812109862230598321004349522358367580427409675851615189207891019278741 : Int) * 5) * (978829997931750183605301045011333432557543325359749408224126343689208984375 : Int) = (201455811696212267319381213351789044879089092481625733260014476628861075616 : Int) * 5 * 978829997931750183605301045011333432557543325359749408224126343689208984375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082P08LogY ^ 2) * q11EdgeS000G008082P08LogH3)) = N3.frac (201455811696212267319381213351789044879089092481625733260014476628861075616) (978829997931750183605301045011333432557543325359749408224126343689208984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (978829997931750183605301045011333432557543325359749408224126343689208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (978829997931750183605301045011333432557543325359749408224126343689208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (201455811696212267319381213351789044879089092481625733260014476628861075616 : Int) * 978829997931750183605301045011333432557543325359749408224126343689208984375 = (201455811696212267319381213351789044879089092481625733260014476628861075616 : Int) * 978829997931750183605301045011333432557543325359749408224126343689208984375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082P08LogY ^ 2) * q11EdgeS000G008082P08LogH3)) = q11EdgeS000G008082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P08LogY ^ 2) 2 3 q11EdgeS000G008082P08LogH3 q11EdgeS000G008082P08LogH2 q11EdgeS000G008082P08LogH3_exact hBridge32
theorem q11EdgeS000G008082P08LogH1_exact : hsum (q11EdgeS000G008082P08LogY ^ 2) 1 5 = q11EdgeS000G008082P08LogH1 := by
  have hBridge1 : q11EdgeS000G008082P08LogY = N3.frac (-364360266227) (1834662989325) := rfl
  have hInt2 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364360266227 : Int) * (-364360266227 : Int) * (3365988284398945063955625 : Int) = (132758403605010316815529 : Int) * 1834662989325 * 1834662989325 := rfl
  have hBridge6 : (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) = N3.frac (132758403605010316815529) (3365988284398945063955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P08LogY ^ 2) = (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) := pow_two q11EdgeS000G008082P08LogY
  have hBridge8 : (q11EdgeS000G008082P08LogY ^ 2) = N3.frac (132758403605010316815529) (3365988284398945063955625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P08LogH1 = N3.frac (1124988387109912288135937931101332100076854497459769473409303624789526611120924244897078074231493989) (3294730305456514745756858561273312142950023052087947477807019584618732109171020930379650726318359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P08LogH2 = N3.frac (201455811696212267319381213351789044879089092481625733260014476628861075616) (978829997931750183605301045011333432557543325359749408224126343689208984375) := rfl
  have hInt19 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (978829997931750183605301045011333432557543325359749408224126343689208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3294730305456514745756858561273312142950023052087947477807019584618732109171020930379650726318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132758403605010316815529 : Int) * (201455811696212267319381213351789044879089092481625733260014476628861075616 : Int) * (3294730305456514745756858561273312142950023052087947477807019584618732109171020930379650726318359375 : Int) = (26744951957740706216985077343561385760180146763786980806963763249949241397250601437194498792040864 : Int) * 3365988284398945063955625 * 978829997931750183605301045011333432557543325359749408224126343689208984375 := rfl
  have hBridge23 : ((q11EdgeS000G008082P08LogY ^ 2) * q11EdgeS000G008082P08LogH2) = N3.frac (26744951957740706216985077343561385760180146763786980806963763249949241397250601437194498792040864) (3294730305456514745756858561273312142950023052087947477807019584618732109171020930379650726318359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3294730305456514745756858561273312142950023052087947477807019584618732109171020930379650726318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3294730305456514745756858561273312142950023052087947477807019584618732109171020930379650726318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3294730305456514745756858561273312142950023052087947477807019584618732109171020930379650726318359375 + (26744951957740706216985077343561385760180146763786980806963763249949241397250601437194498792040864 : Int) * 3) * (3294730305456514745756858561273312142950023052087947477807019584618732109171020930379650726318359375 : Int) = (1124988387109912288135937931101332100076854497459769473409303624789526611120924244897078074231493989 : Int) * 3 * 3294730305456514745756858561273312142950023052087947477807019584618732109171020930379650726318359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082P08LogY ^ 2) * q11EdgeS000G008082P08LogH2)) = N3.frac (1124988387109912288135937931101332100076854497459769473409303624789526611120924244897078074231493989) (3294730305456514745756858561273312142950023052087947477807019584618732109171020930379650726318359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3294730305456514745756858561273312142950023052087947477807019584618732109171020930379650726318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3294730305456514745756858561273312142950023052087947477807019584618732109171020930379650726318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1124988387109912288135937931101332100076854497459769473409303624789526611120924244897078074231493989 : Int) * 3294730305456514745756858561273312142950023052087947477807019584618732109171020930379650726318359375 = (1124988387109912288135937931101332100076854497459769473409303624789526611120924244897078074231493989 : Int) * 3294730305456514745756858561273312142950023052087947477807019584618732109171020930379650726318359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082P08LogY ^ 2) * q11EdgeS000G008082P08LogH2)) = q11EdgeS000G008082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P08LogY ^ 2) 1 4 q11EdgeS000G008082P08LogH2 q11EdgeS000G008082P08LogH1 q11EdgeS000G008082P08LogH2_exact hBridge32
theorem q11EdgeS000G008082P08LogH0_exact : hsum (q11EdgeS000G008082P08LogY ^ 2) 0 6 = q11EdgeS000G008082P08LogH0 := by
  have hBridge1 : q11EdgeS000G008082P08LogY = N3.frac (-364360266227) (1834662989325) := rfl
  have hInt2 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364360266227 : Int) * (-364360266227 : Int) * (3365988284398945063955625 : Int) = (132758403605010316815529 : Int) * 1834662989325 * 1834662989325 := rfl
  have hBridge6 : (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) = N3.frac (132758403605010316815529) (3365988284398945063955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P08LogY ^ 2) = (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) := pow_two q11EdgeS000G008082P08LogY
  have hBridge8 : (q11EdgeS000G008082P08LogY ^ 2) = N3.frac (132758403605010316815529) (3365988284398945063955625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P08LogH0 = N3.frac (11239375270767673619459871778218249018229935493810329998954775714433709711183841253743490035230240775842566251490924388089556) (11090023608420786298117709797049345620367879626562623816879072202011156224911552406801315711470873359874689864253997802734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P08LogH1 = N3.frac (1124988387109912288135937931101332100076854497459769473409303624789526611120924244897078074231493989) (3294730305456514745756858561273312142950023052087947477807019584618732109171020930379650726318359375) := rfl
  have hInt19 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3294730305456514745756858561273312142950023052087947477807019584618732109171020930379650726318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11090023608420786298117709797049345620367879626562623816879072202011156224911552406801315711470873359874689864253997802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132758403605010316815529 : Int) * (1124988387109912288135937931101332100076854497459769473409303624789526611120924244897078074231493989 : Int) * (11090023608420786298117709797049345620367879626562623816879072202011156224911552406801315711470873359874689864253997802734375 : Int) = (149351662346887321342161981168903397862055867247706182075703512422553486272288846942174323759367415967876387236926585355181 : Int) * 3365988284398945063955625 * 3294730305456514745756858561273312142950023052087947477807019584618732109171020930379650726318359375 := rfl
  have hBridge23 : ((q11EdgeS000G008082P08LogY ^ 2) * q11EdgeS000G008082P08LogH1) = N3.frac (149351662346887321342161981168903397862055867247706182075703512422553486272288846942174323759367415967876387236926585355181) (11090023608420786298117709797049345620367879626562623816879072202011156224911552406801315711470873359874689864253997802734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11090023608420786298117709797049345620367879626562623816879072202011156224911552406801315711470873359874689864253997802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11090023608420786298117709797049345620367879626562623816879072202011156224911552406801315711470873359874689864253997802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11090023608420786298117709797049345620367879626562623816879072202011156224911552406801315711470873359874689864253997802734375 + (149351662346887321342161981168903397862055867247706182075703512422553486272288846942174323759367415967876387236926585355181 : Int) * 1) * (11090023608420786298117709797049345620367879626562623816879072202011156224911552406801315711470873359874689864253997802734375 : Int) = (11239375270767673619459871778218249018229935493810329998954775714433709711183841253743490035230240775842566251490924388089556 : Int) * 1 * 11090023608420786298117709797049345620367879626562623816879072202011156224911552406801315711470873359874689864253997802734375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082P08LogY ^ 2) * q11EdgeS000G008082P08LogH1)) = N3.frac (11239375270767673619459871778218249018229935493810329998954775714433709711183841253743490035230240775842566251490924388089556) (11090023608420786298117709797049345620367879626562623816879072202011156224911552406801315711470873359874689864253997802734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11090023608420786298117709797049345620367879626562623816879072202011156224911552406801315711470873359874689864253997802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11090023608420786298117709797049345620367879626562623816879072202011156224911552406801315711470873359874689864253997802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11239375270767673619459871778218249018229935493810329998954775714433709711183841253743490035230240775842566251490924388089556 : Int) * 11090023608420786298117709797049345620367879626562623816879072202011156224911552406801315711470873359874689864253997802734375 = (11239375270767673619459871778218249018229935493810329998954775714433709711183841253743490035230240775842566251490924388089556 : Int) * 11090023608420786298117709797049345620367879626562623816879072202011156224911552406801315711470873359874689864253997802734375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082P08LogY ^ 2) * q11EdgeS000G008082P08LogH1)) = q11EdgeS000G008082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P08LogY ^ 2) 0 5 q11EdgeS000G008082P08LogH1 q11EdgeS000G008082P08LogH0 q11EdgeS000G008082P08LogH1_exact hBridge32
theorem q11EdgeS000G008082P08LogP0_exact : (q11EdgeS000G008082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G008082P08LogP0 := by
  have hBridge1 : q11EdgeS000G008082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G008082P08LogP1_exact : (q11EdgeS000G008082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G008082P08LogP1 := by
  have hBridge1 : q11EdgeS000G008082P08LogP1 = N3.frac (132758403605010316815529) (3365988284398945063955625) := rfl
  have hBridge2 : q11EdgeS000G008082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082P08LogY = N3.frac (-364360266227) (1834662989325) := rfl
  have hInt4 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364360266227 : Int) * (-364360266227 : Int) * (3365988284398945063955625 : Int) = (132758403605010316815529 : Int) * 1834662989325 * 1834662989325 := rfl
  have hBridge8 : (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) = N3.frac (132758403605010316815529) (3365988284398945063955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P08LogY ^ 2) = (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) := pow_two q11EdgeS000G008082P08LogY
  have hBridge10 : (q11EdgeS000G008082P08LogY ^ 2) = N3.frac (132758403605010316815529) (3365988284398945063955625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132758403605010316815529 : Int) * (3365988284398945063955625 : Int) = (132758403605010316815529 : Int) * 1 * 3365988284398945063955625 := rfl
  have hBridge15 : (q11EdgeS000G008082P08LogP0 * (q11EdgeS000G008082P08LogY ^ 2)) = N3.frac (132758403605010316815529) (3365988284398945063955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132758403605010316815529 : Int) * 3365988284398945063955625 = (132758403605010316815529 : Int) * 3365988284398945063955625 := rfl
  have hBridge19 : (q11EdgeS000G008082P08LogP0 * (q11EdgeS000G008082P08LogY ^ 2)) = q11EdgeS000G008082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P08LogY ^ 2) 0 q11EdgeS000G008082P08LogP0 q11EdgeS000G008082P08LogP1 q11EdgeS000G008082P08LogP0_exact hBridge19
theorem q11EdgeS000G008082P08LogP2_exact : (q11EdgeS000G008082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G008082P08LogP2 := by
  have hBridge1 : q11EdgeS000G008082P08LogP2 = N3.frac (17624793727750816283944834733600772659415549841) (11329877130710953478627686055849557721571969140625) := rfl
  have hBridge2 : q11EdgeS000G008082P08LogP1 = N3.frac (132758403605010316815529) (3365988284398945063955625) := rfl
  have hBridge3 : q11EdgeS000G008082P08LogY = N3.frac (-364360266227) (1834662989325) := rfl
  have hInt4 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364360266227 : Int) * (-364360266227 : Int) * (3365988284398945063955625 : Int) = (132758403605010316815529 : Int) * 1834662989325 * 1834662989325 := rfl
  have hBridge8 : (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) = N3.frac (132758403605010316815529) (3365988284398945063955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P08LogY ^ 2) = (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) := pow_two q11EdgeS000G008082P08LogY
  have hBridge10 : (q11EdgeS000G008082P08LogY ^ 2) = N3.frac (132758403605010316815529) (3365988284398945063955625) := hBridge9.trans hBridge8
  have hInt11 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11329877130710953478627686055849557721571969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132758403605010316815529 : Int) * (132758403605010316815529 : Int) * (11329877130710953478627686055849557721571969140625 : Int) = (17624793727750816283944834733600772659415549841 : Int) * 3365988284398945063955625 * 3365988284398945063955625 := rfl
  have hBridge15 : (q11EdgeS000G008082P08LogP1 * (q11EdgeS000G008082P08LogY ^ 2)) = N3.frac (17624793727750816283944834733600772659415549841) (11329877130710953478627686055849557721571969140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11329877130710953478627686055849557721571969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11329877130710953478627686055849557721571969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17624793727750816283944834733600772659415549841 : Int) * 11329877130710953478627686055849557721571969140625 = (17624793727750816283944834733600772659415549841 : Int) * 11329877130710953478627686055849557721571969140625 := rfl
  have hBridge19 : (q11EdgeS000G008082P08LogP1 * (q11EdgeS000G008082P08LogY ^ 2)) = q11EdgeS000G008082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P08LogY ^ 2) 1 q11EdgeS000G008082P08LogP1 q11EdgeS000G008082P08LogP2 q11EdgeS000G008082P08LogP1_exact hBridge19
theorem q11EdgeS000G008082P08LogP3_exact : (q11EdgeS000G008082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G008082P08LogP3 := by
  have hBridge1 : q11EdgeS000G008082P08LogP3 = N3.frac (2339839479163797188837780532538074659802897720233930633777663702280889) (38136233685652604556050690065376627242501688001029197723017909494384765625) := rfl
  have hBridge2 : q11EdgeS000G008082P08LogP2 = N3.frac (17624793727750816283944834733600772659415549841) (11329877130710953478627686055849557721571969140625) := rfl
  have hBridge3 : q11EdgeS000G008082P08LogY = N3.frac (-364360266227) (1834662989325) := rfl
  have hInt4 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364360266227 : Int) * (-364360266227 : Int) * (3365988284398945063955625 : Int) = (132758403605010316815529 : Int) * 1834662989325 * 1834662989325 := rfl
  have hBridge8 : (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) = N3.frac (132758403605010316815529) (3365988284398945063955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P08LogY ^ 2) = (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) := pow_two q11EdgeS000G008082P08LogY
  have hBridge10 : (q11EdgeS000G008082P08LogY ^ 2) = N3.frac (132758403605010316815529) (3365988284398945063955625) := hBridge9.trans hBridge8
  have hInt11 : (11329877130710953478627686055849557721571969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38136233685652604556050690065376627242501688001029197723017909494384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17624793727750816283944834733600772659415549841 : Int) * (132758403605010316815529 : Int) * (38136233685652604556050690065376627242501688001029197723017909494384765625 : Int) = (2339839479163797188837780532538074659802897720233930633777663702280889 : Int) * 11329877130710953478627686055849557721571969140625 * 3365988284398945063955625 := rfl
  have hBridge15 : (q11EdgeS000G008082P08LogP2 * (q11EdgeS000G008082P08LogY ^ 2)) = N3.frac (2339839479163797188837780532538074659802897720233930633777663702280889) (38136233685652604556050690065376627242501688001029197723017909494384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38136233685652604556050690065376627242501688001029197723017909494384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38136233685652604556050690065376627242501688001029197723017909494384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2339839479163797188837780532538074659802897720233930633777663702280889 : Int) * 38136233685652604556050690065376627242501688001029197723017909494384765625 = (2339839479163797188837780532538074659802897720233930633777663702280889 : Int) * 38136233685652604556050690065376627242501688001029197723017909494384765625 := rfl
  have hBridge19 : (q11EdgeS000G008082P08LogP2 * (q11EdgeS000G008082P08LogY ^ 2)) = q11EdgeS000G008082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P08LogY ^ 2) 2 q11EdgeS000G008082P08LogP2 q11EdgeS000G008082P08LogP3 q11EdgeS000G008082P08LogP2_exact hBridge19
theorem q11EdgeS000G008082P08LogP4_exact : (q11EdgeS000G008082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G008082P08LogP4 := by
  have hBridge1 : q11EdgeS000G008082P08LogP4 = N3.frac (310633353945764514792364473145873958875396147989784554021907831734440087153021876108355125281) (128366115797007068016500982906752421153897002029400551083390373426703848409260555729077301025390625) := rfl
  have hBridge2 : q11EdgeS000G008082P08LogP3 = N3.frac (2339839479163797188837780532538074659802897720233930633777663702280889) (38136233685652604556050690065376627242501688001029197723017909494384765625) := rfl
  have hBridge3 : q11EdgeS000G008082P08LogY = N3.frac (-364360266227) (1834662989325) := rfl
  have hInt4 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364360266227 : Int) * (-364360266227 : Int) * (3365988284398945063955625 : Int) = (132758403605010316815529 : Int) * 1834662989325 * 1834662989325 := rfl
  have hBridge8 : (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) = N3.frac (132758403605010316815529) (3365988284398945063955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P08LogY ^ 2) = (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) := pow_two q11EdgeS000G008082P08LogY
  have hBridge10 : (q11EdgeS000G008082P08LogY ^ 2) = N3.frac (132758403605010316815529) (3365988284398945063955625) := hBridge9.trans hBridge8
  have hInt11 : (38136233685652604556050690065376627242501688001029197723017909494384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128366115797007068016500982906752421153897002029400551083390373426703848409260555729077301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2339839479163797188837780532538074659802897720233930633777663702280889 : Int) * (132758403605010316815529 : Int) * (128366115797007068016500982906752421153897002029400551083390373426703848409260555729077301025390625 : Int) = (310633353945764514792364473145873958875396147989784554021907831734440087153021876108355125281 : Int) * 38136233685652604556050690065376627242501688001029197723017909494384765625 * 3365988284398945063955625 := rfl
  have hBridge15 : (q11EdgeS000G008082P08LogP3 * (q11EdgeS000G008082P08LogY ^ 2)) = N3.frac (310633353945764514792364473145873958875396147989784554021907831734440087153021876108355125281) (128366115797007068016500982906752421153897002029400551083390373426703848409260555729077301025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128366115797007068016500982906752421153897002029400551083390373426703848409260555729077301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128366115797007068016500982906752421153897002029400551083390373426703848409260555729077301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (310633353945764514792364473145873958875396147989784554021907831734440087153021876108355125281 : Int) * 128366115797007068016500982906752421153897002029400551083390373426703848409260555729077301025390625 = (310633353945764514792364473145873958875396147989784554021907831734440087153021876108355125281 : Int) * 128366115797007068016500982906752421153897002029400551083390373426703848409260555729077301025390625 := rfl
  have hBridge19 : (q11EdgeS000G008082P08LogP3 * (q11EdgeS000G008082P08LogY ^ 2)) = q11EdgeS000G008082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P08LogY ^ 2) 3 q11EdgeS000G008082P08LogP3 q11EdgeS000G008082P08LogP4 q11EdgeS000G008082P08LogP3_exact hBridge19
theorem q11EdgeS000G008082P08LogP5_exact : (q11EdgeS000G008082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G008082P08LogP5 := by
  have hBridge1 : q11EdgeS000G008082P08LogP5 = N3.frac (41239188176309829482101528514933106088846192975031329634190973728931521827076898214282576844216048430248145761288649) (432078841886524141485105576508416063131216089346595733125158657221213878892657885979272040706657403631481423282623291015625) := rfl
  have hBridge2 : q11EdgeS000G008082P08LogP4 = N3.frac (310633353945764514792364473145873958875396147989784554021907831734440087153021876108355125281) (128366115797007068016500982906752421153897002029400551083390373426703848409260555729077301025390625) := rfl
  have hBridge3 : q11EdgeS000G008082P08LogY = N3.frac (-364360266227) (1834662989325) := rfl
  have hInt4 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364360266227 : Int) * (-364360266227 : Int) * (3365988284398945063955625 : Int) = (132758403605010316815529 : Int) * 1834662989325 * 1834662989325 := rfl
  have hBridge8 : (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) = N3.frac (132758403605010316815529) (3365988284398945063955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P08LogY ^ 2) = (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) := pow_two q11EdgeS000G008082P08LogY
  have hBridge10 : (q11EdgeS000G008082P08LogY ^ 2) = N3.frac (132758403605010316815529) (3365988284398945063955625) := hBridge9.trans hBridge8
  have hInt11 : (128366115797007068016500982906752421153897002029400551083390373426703848409260555729077301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (432078841886524141485105576508416063131216089346595733125158657221213878892657885979272040706657403631481423282623291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310633353945764514792364473145873958875396147989784554021907831734440087153021876108355125281 : Int) * (132758403605010316815529 : Int) * (432078841886524141485105576508416063131216089346595733125158657221213878892657885979272040706657403631481423282623291015625 : Int) = (41239188176309829482101528514933106088846192975031329634190973728931521827076898214282576844216048430248145761288649 : Int) * 128366115797007068016500982906752421153897002029400551083390373426703848409260555729077301025390625 * 3365988284398945063955625 := rfl
  have hBridge15 : (q11EdgeS000G008082P08LogP4 * (q11EdgeS000G008082P08LogY ^ 2)) = N3.frac (41239188176309829482101528514933106088846192975031329634190973728931521827076898214282576844216048430248145761288649) (432078841886524141485105576508416063131216089346595733125158657221213878892657885979272040706657403631481423282623291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (432078841886524141485105576508416063131216089346595733125158657221213878892657885979272040706657403631481423282623291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (432078841886524141485105576508416063131216089346595733125158657221213878892657885979272040706657403631481423282623291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41239188176309829482101528514933106088846192975031329634190973728931521827076898214282576844216048430248145761288649 : Int) * 432078841886524141485105576508416063131216089346595733125158657221213878892657885979272040706657403631481423282623291015625 = (41239188176309829482101528514933106088846192975031329634190973728931521827076898214282576844216048430248145761288649 : Int) * 432078841886524141485105576508416063131216089346595733125158657221213878892657885979272040706657403631481423282623291015625 := rfl
  have hBridge19 : (q11EdgeS000G008082P08LogP4 * (q11EdgeS000G008082P08LogY ^ 2)) = q11EdgeS000G008082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P08LogY ^ 2) 4 q11EdgeS000G008082P08LogP4 q11EdgeS000G008082P08LogP5 q11EdgeS000G008082P08LogP4_exact hBridge19
theorem q11EdgeS000G008082P08LogP6_exact : (q11EdgeS000G008082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G008082P08LogP6 := by
  have hBridge1 : q11EdgeS000G008082P08LogP6 = N3.frac (5474848788253509699010543552611621854796263373924218559953099631884274379453060142264193301600035630179490569222304648990693163261054630321) (1454372319726704438932315486784000086385583094299888533344434384816766067468723655484765839443623594688223370644432084884266461701452732086181640625) := rfl
  have hBridge2 : q11EdgeS000G008082P08LogP5 = N3.frac (41239188176309829482101528514933106088846192975031329634190973728931521827076898214282576844216048430248145761288649) (432078841886524141485105576508416063131216089346595733125158657221213878892657885979272040706657403631481423282623291015625) := rfl
  have hBridge3 : q11EdgeS000G008082P08LogY = N3.frac (-364360266227) (1834662989325) := rfl
  have hInt4 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364360266227 : Int) * (-364360266227 : Int) * (3365988284398945063955625 : Int) = (132758403605010316815529 : Int) * 1834662989325 * 1834662989325 := rfl
  have hBridge8 : (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) = N3.frac (132758403605010316815529) (3365988284398945063955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P08LogY ^ 2) = (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) := pow_two q11EdgeS000G008082P08LogY
  have hBridge10 : (q11EdgeS000G008082P08LogY ^ 2) = N3.frac (132758403605010316815529) (3365988284398945063955625) := hBridge9.trans hBridge8
  have hInt11 : (432078841886524141485105576508416063131216089346595733125158657221213878892657885979272040706657403631481423282623291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1454372319726704438932315486784000086385583094299888533344434384816766067468723655484765839443623594688223370644432084884266461701452732086181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41239188176309829482101528514933106088846192975031329634190973728931521827076898214282576844216048430248145761288649 : Int) * (132758403605010316815529 : Int) * (1454372319726704438932315486784000086385583094299888533344434384816766067468723655484765839443623594688223370644432084884266461701452732086181640625 : Int) = (5474848788253509699010543552611621854796263373924218559953099631884274379453060142264193301600035630179490569222304648990693163261054630321 : Int) * 432078841886524141485105576508416063131216089346595733125158657221213878892657885979272040706657403631481423282623291015625 * 3365988284398945063955625 := rfl
  have hBridge15 : (q11EdgeS000G008082P08LogP5 * (q11EdgeS000G008082P08LogY ^ 2)) = N3.frac (5474848788253509699010543552611621854796263373924218559953099631884274379453060142264193301600035630179490569222304648990693163261054630321) (1454372319726704438932315486784000086385583094299888533344434384816766067468723655484765839443623594688223370644432084884266461701452732086181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1454372319726704438932315486784000086385583094299888533344434384816766067468723655484765839443623594688223370644432084884266461701452732086181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1454372319726704438932315486784000086385583094299888533344434384816766067468723655484765839443623594688223370644432084884266461701452732086181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5474848788253509699010543552611621854796263373924218559953099631884274379453060142264193301600035630179490569222304648990693163261054630321 : Int) * 1454372319726704438932315486784000086385583094299888533344434384816766067468723655484765839443623594688223370644432084884266461701452732086181640625 = (5474848788253509699010543552611621854796263373924218559953099631884274379453060142264193301600035630179490569222304648990693163261054630321 : Int) * 1454372319726704438932315486784000086385583094299888533344434384816766067468723655484765839443623594688223370644432084884266461701452732086181640625 := rfl
  have hBridge19 : (q11EdgeS000G008082P08LogP5 * (q11EdgeS000G008082P08LogY ^ 2)) = q11EdgeS000G008082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P08LogY ^ 2) 5 q11EdgeS000G008082P08LogP5 q11EdgeS000G008082P08LogP6 q11EdgeS000G008082P08LogP5_exact hBridge19
def q11EdgeS000G008082P08LogPositive : QI := ⟨((319520504293 : Rat) / 1099511627776), ((159760253859 : Rat) / 549755813888)⟩
theorem q11EdgeS000G008082P08LogPositive_exact : logPos q11EdgeS000G008082P08LogArgument q11EdgeS000G008082P08LogK = q11EdgeS000G008082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G008082P08LogArgument q11EdgeS000G008082P08LogK q11EdgeS000G008082P08LogDown q11EdgeS000G008082P08LogUp q11EdgeS000G008082P08LogY q11EdgeS000G008082P08LogH0 q11EdgeS000G008082P08LogP6 q11EdgeS000G008082P08LogPositive
    q11EdgeS000G008082P08LogDown_exact q11EdgeS000G008082P08LogUp_exact q11EdgeS000G008082P08LogY_exact q11EdgeS000G008082P08LogH0_exact q11EdgeS000G008082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P08LogDown = N3.frac (735151361549) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G008082P08LogUp = N3.frac (367575680775) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G008082P08LogY = N3.frac (-364360266227) (1834662989325) := rfl
  have hBridge7 : q11EdgeS000G008082P08LogH0 = N3.frac (11239375270767673619459871778218249018229935493810329998954775714433709711183841253743490035230240775842566251490924388089556) (11090023608420786298117709797049345620367879626562623816879072202011156224911552406801315711470873359874689864253997802734375) := rfl
  have hBridge8 : q11EdgeS000G008082P08LogP6 = N3.frac (5474848788253509699010543552611621854796263373924218559953099631884274379453060142264193301600035630179490569222304648990693163261054630321) (1454372319726704438932315486784000086385583094299888533344434384816766067468723655484765839443623594688223370644432084884266461701452732086181640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (735151361549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735151361548 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G008082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834662989325 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834662989324 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364360266227 : Int) * 1 < (0 : Int) * 1834662989325 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364360266226 rfl
  have hBridge16 : q11EdgeS000G008082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G008082P08LogY) = N3.frac (364360266227) (1834662989325) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364360266227) (1834662989325))
  have hInt18 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11090023608420786298117709797049345620367879626562623816879072202011156224911552406801315711470873359874689864253997802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20346455865110103032171638076977391500399230641881148086190799998174298156595810772388500344550241711096205013759518069846630096435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364360266227 : Int) * (11239375270767673619459871778218249018229935493810329998954775714433709711183841253743490035230240775842566251490924388089556 : Int) * (20346455865110103032171638076977391500399230641881148086190799998174298156595810772388500344550241711096205013759518069846630096435546875 : Int) = (-4095181765882069770651843569054885111992040672825768549061886711044140596910179678554483489604612138327308469632118645718637692078225212 : Int) * 1834662989325 * 11090023608420786298117709797049345620367879626562623816879072202011156224911552406801315711470873359874689864253997802734375 := rfl
  have hBridge22 : (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogH0) = N3.frac (-4095181765882069770651843569054885111992040672825768549061886711044140596910179678554483489604612138327308469632118645718637692078225212) (20346455865110103032171638076977391500399230641881148086190799998174298156595810772388500344550241711096205013759518069846630096435546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20346455865110103032171638076977391500399230641881148086190799998174298156595810772388500344550241711096205013759518069846630096435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20346455865110103032171638076977391500399230641881148086190799998174298156595810772388500344550241711096205013759518069846630096435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4095181765882069770651843569054885111992040672825768549061886711044140596910179678554483489604612138327308469632118645718637692078225212 : Int) * (20346455865110103032171638076977391500399230641881148086190799998174298156595810772388500344550241711096205013759518069846630096435546875 : Int) = (-8190363531764139541303687138109770223984081345651537098123773422088281193820359357108966979209224276654616939264237291437275384156450424 : Int) * 1 * 20346455865110103032171638076977391500399230641881148086190799998174298156595810772388500344550241711096205013759518069846630096435546875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogH0)) = N3.frac (-8190363531764139541303687138109770223984081345651537098123773422088281193820359357108966979209224276654616939264237291437275384156450424) (20346455865110103032171638076977391500399230641881148086190799998174298156595810772388500344550241711096205013759518069846630096435546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1454372319726704438932315486784000086385583094299888533344434384816766067468723655484765839443623594688223370644432084884266461701452732086181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2668283067701330232962308842327126129069232114371416864599989928299245425721393177714021926991281459040798080559841220520710453285027895144422352313995361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364360266227 : Int) * (5474848788253509699010543552611621854796263373924218559953099631884274379453060142264193301600035630179490569222304648990693163261054630321 : Int) * (2668283067701330232962308842327126129069232114371416864599989928299245425721393177714021926991281459040798080559841220520710453285027895144422352313995361328125 : Int) = (1994817362040617144298608287309548920147818059767837524227445942507209910552232212085223965940379087284884899597074694252748747811066640604550626468867 : Int) * 1834662989325 * 1454372319726704438932315486784000086385583094299888533344434384816766067468723655484765839443623594688223370644432084884266461701452732086181640625 := rfl
  have hBridge32 : ((-q11EdgeS000G008082P08LogY) * q11EdgeS000G008082P08LogP6) = N3.frac (1994817362040617144298608287309548920147818059767837524227445942507209910552232212085223965940379087284884899597074694252748747811066640604550626468867) (2668283067701330232962308842327126129069232114371416864599989928299245425721393177714021926991281459040798080559841220520710453285027895144422352313995361328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834662989325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364360266227 : Int) * (-364360266227 : Int) * (3365988284398945063955625 : Int) = (132758403605010316815529 : Int) * 1834662989325 * 1834662989325 := rfl
  have hBridge37 : (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) = N3.frac (132758403605010316815529) (3365988284398945063955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G008082P08LogY ^ 2) = (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogY) := pow_two q11EdgeS000G008082P08LogY
  have hBridge39 : (q11EdgeS000G008082P08LogY ^ 2) = N3.frac (132758403605010316815529) (3365988284398945063955625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3365988284398945063955625 - (132758403605010316815529 : Int) * 1) * (3365988284398945063955625 : Int) = (3233229880793934747140096 : Int) * 1 * 3365988284398945063955625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G008082P08LogY ^ 2)) = N3.frac (3233229880793934747140096) (3365988284398945063955625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2668283067701330232962308842327126129069232114371416864599989928299245425721393177714021926991281459040798080559841220520710453285027895144422352313995361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3365988284398945063955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2563042950830999723608802118619427127863554055608961517634028472509824463395932181461664915471664492503910101209787334058899216116985364480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3233229880793934747140096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1994817362040617144298608287309548920147818059767837524227445942507209910552232212085223965940379087284884899597074694252748747811066640604550626468867 : Int) * 3365988284398945063955625 * (2563042950830999723608802118619427127863554055608961517634028472509824463395932181461664915471664492503910101209787334058899216116985364480000000000000000000000 : Int) = (1994817362040617144298608287309548920147818059767837524227445942507209910552232212085223965940379087284884899597074694252748747811066640604550626468867 : Int) * 2668283067701330232962308842327126129069232114371416864599989928299245425721393177714021926991281459040798080559841220520710453285027895144422352313995361328125 * (3233229880793934747140096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G008082P08LogY) * q11EdgeS000G008082P08LogP6) / ((1 : Rat) - (q11EdgeS000G008082P08LogY ^ 2))) = N3.frac (1994817362040617144298608287309548920147818059767837524227445942507209910552232212085223965940379087284884899597074694252748747811066640604550626468867) (2563042950830999723608802118619427127863554055608961517634028472509824463395932181461664915471664492503910101209787334058899216116985364480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2563042950830999723608802118619427127863554055608961517634028472509824463395932181461664915471664492503910101209787334058899216116985364480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1281521475415499861804401059309713563931777027804480758817014236254912231697966090730832457735832246251955050604893667029449608058492682240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1994817362040617144298608287309548920147818059767837524227445942507209910552232212085223965940379087284884899597074694252748747811066640604550626468867 : Int) * (1281521475415499861804401059309713563931777027804480758817014236254912231697966090730832457735832246251955050604893667029449608058492682240000000000000000000000 : Int) = (1994817362040617144298608287309548920147818059767837524227445942507209910552232212085223965940379087284884899597074694252748747811066640604550626468867 : Int) * 1 * 2563042950830999723608802118619427127863554055608961517634028472509824463395932181461664915471664492503910101209787334058899216116985364480000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G008082P08LogY) * q11EdgeS000G008082P08LogP6) / ((1 : Rat) - (q11EdgeS000G008082P08LogY ^ 2)))) = N3.frac (1994817362040617144298608287309548920147818059767837524227445942507209910552232212085223965940379087284884899597074694252748747811066640604550626468867) (1281521475415499861804401059309713563931777027804480758817014236254912231697966090730832457735832246251955050604893667029449608058492682240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G008082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G008082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G008082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G008082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((367575680775 : Int) * 1099511627776 - (735151361549 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G008082P08LogUp - q11EdgeS000G008082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735151361549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (735151361549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (735151361549 : Int) = (1 : Int) * 1099511627776 * (735151361549 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G008082P08LogUp - q11EdgeS000G008082P08LogDown) / q11EdgeS000G008082P08LogDown) = N3.frac (1) (735151361549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (20346455865110103032171638076977391500399230641881148086190799998174298156595810772388500344550241711096205013759518069846630096435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1281521475415499861804401059309713563931777027804480758817014236254912231697966090730832457735832246251955050604893667029449608058492682240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1794130065581699806526161483033598989504487838926273062343819930756877124377152527023165440830165144752737070846851133841229451281889755136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8190363531764139541303687138109770223984081345651537098123773422088281193820359357108966979209224276654616939264237291437275384156450424 : Int) * 1281521475415499861804401059309713563931777027804480758817014236254912231697966090730832457735832246251955050604893667029449608058492682240000000000000000000000 - (1994817362040617144298608287309548920147818059767837524227445942507209910552232212085223965940379087284884899597074694252748747811066640604550626468867 : Int) * 20346455865110103032171638076977391500399230641881148086190799998174298156595810772388500344550241711096205013759518069846630096435546875) * (1794130065581699806526161483033598989504487838926273062343819930756877124377152527023165440830165144752737070846851133841229451281889755136000000000000000000000 : Int) = (-722218042032692287138933124804920609491380495991092169258667698000408666461506305546683476870516737338288763163964696246926537390889024890572703974059917236433 : Int) * 20346455865110103032171638076977391500399230641881148086190799998174298156595810772388500344550241711096205013759518069846630096435546875 * 1281521475415499861804401059309713563931777027804480758817014236254912231697966090730832457735832246251955050604893667029449608058492682240000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P08LogY) * q11EdgeS000G008082P08LogP6) / ((1 : Rat) - (q11EdgeS000G008082P08LogY ^ 2))))) = N3.frac (-722218042032692287138933124804920609491380495991092169258667698000408666461506305546683476870516737338288763163964696246926537390889024890572703974059917236433) (1794130065581699806526161483033598989504487838926273062343819930756877124377152527023165440830165144752737070846851133841229451281889755136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G008082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1794130065581699806526161483033598989504487838926273062343819930756877124377152527023165440830165144752737070846851133841229451281889755136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1794130065581699806526161483033598989504487838926273062343819930756877124377152527023165440830165144752737070846851133841229451281889755136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-722218042032692287138933124804920609491380495991092169258667698000408666461506305546683476870516737338288763163964696246926537390889024890572703974059917236433 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1794130065581699806526161483033598989504487838926273062343819930756877124377152527023165440830165144752737070846851133841229451281889755136000000000000000000000) * (1794130065581699806526161483033598989504487838926273062343819930756877124377152527023165440830165144752737070846851133841229451281889755136000000000000000000000 : Int) = (521378154483092708067708703642536902857061028890137210292600904376258360272417301399311308263758918373790762100770332147910532856964748802567098734049967679279 : Int) * 1794130065581699806526161483033598989504487838926273062343819930756877124377152527023165440830165144752737070846851133841229451281889755136000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P08LogY) * q11EdgeS000G008082P08LogP6) / ((1 : Rat) - (q11EdgeS000G008082P08LogY ^ 2))))) + ((q11EdgeS000G008082P08LogK : Rat) * L2.lo)) = N3.frac (521378154483092708067708703642536902857061028890137210292600904376258360272417301399311308263758918373790762100770332147910532856964748802567098734049967679279) (1794130065581699806526161483033598989504487838926273062343819930756877124377152527023165440830165144752737070846851133841229451281889755136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (20346455865110103032171638076977391500399230641881148086190799998174298156595810772388500344550241711096205013759518069846630096435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1281521475415499861804401059309713563931777027804480758817014236254912231697966090730832457735832246251955050604893667029449608058492682240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8970650327908499032630807415167994947522439194631365311719099653784385621885762635115827204150825723763685354234255669206147256409448775680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8190363531764139541303687138109770223984081345651537098123773422088281193820359357108966979209224276654616939264237291437275384156450424 : Int) * 1281521475415499861804401059309713563931777027804480758817014236254912231697966090730832457735832246251955050604893667029449608058492682240000000000000000000000 + (1994817362040617144298608287309548920147818059767837524227445942507209910552232212085223965940379087284884899597074694252748747811066640604550626468867 : Int) * 20346455865110103032171638076977391500399230641881148086190799998174298156595810772388500344550241711096205013759518069846630096435546875) * (8970650327908499032630807415167994947522439194631365311719099653784385621885762635115827204150825723763685354234255669206147256409448775680000000000000000000000 : Int) = (-3611090182236018367126025603844087025123217597886008009543613150817800137206592780002166415159448163526136593831434886875586967415962655097930551406590815618027 : Int) * 20346455865110103032171638076977391500399230641881148086190799998174298156595810772388500344550241711096205013759518069846630096435546875 * 1281521475415499861804401059309713563931777027804480758817014236254912231697966090730832457735832246251955050604893667029449608058492682240000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P08LogY) * q11EdgeS000G008082P08LogP6) / ((1 : Rat) - (q11EdgeS000G008082P08LogY ^ 2))))) = N3.frac (-3611090182236018367126025603844087025123217597886008009543613150817800137206592780002166415159448163526136593831434886875586967415962655097930551406590815618027) (8970650327908499032630807415167994947522439194631365311719099653784385621885762635115827204150825723763685354234255669206147256409448775680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8970650327908499032630807415167994947522439194631365311719099653784385621885762635115827204150825723763685354234255669206147256409448775680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735151361549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8970650327908499032630807415167994947522439194631365311719099653784385621885762635115827204150825723763685354234255669206147256409448775680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3611090182236018367126025603844087025123217597886008009543613150817800137206592780002166415159448163526136593831434886875586967415962655097930551406590815618027 : Int) * 735151361549 + (1 : Int) * 8970650327908499032630807415167994947522439194631365311719099653784385621885762635115827204150825723763685354234255669206147256409448775680000000000000000000000) * (8970650327908499032630807415167994947522439194631365311719099653784385621885762635115827204150825723763685354234255669206147256409448775680000000000000000000000 : Int) = (-3611090182223815913594542102932978237262360641094069254068933442571813580668424627059807315494038333062882063041772174205033363675749734777930551406590815618027 : Int) * 8970650327908499032630807415167994947522439194631365311719099653784385621885762635115827204150825723763685354234255669206147256409448775680000000000000000000000 * 735151361549 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P08LogY) * q11EdgeS000G008082P08LogP6) / ((1 : Rat) - (q11EdgeS000G008082P08LogY ^ 2))))) + ((q11EdgeS000G008082P08LogUp - q11EdgeS000G008082P08LogDown) / q11EdgeS000G008082P08LogDown)) = N3.frac (-3611090182223815913594542102932978237262360641094069254068933442571813580668424627059807315494038333062882063041772174205033363675749734777930551406590815618027) (8970650327908499032630807415167994947522439194631365311719099653784385621885762635115827204150825723763685354234255669206147256409448775680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G008082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8970650327908499032630807415167994947522439194631365311719099653784385621885762635115827204150825723763685354234255669206147256409448775680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8970650327908499032630807415167994947522439194631365311719099653784385621885762635115827204150825723763685354234255669206147256409448775680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3611090182223815913594542102932978237262360641094069254068933442571813580668424627059807315494038333062882063041772174205033363675749734777930551406590815618027 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 8970650327908499032630807415167994947522439194631365311719099653784385621885762635115827204150825723763685354234255669206147256409448775680000000000000000000000) * (8970650327908499032630807415167994947522439194631365311719099653784385621885762635115827204150825723763685354234255669206147256409448775680000000000000000000000 : Int) = (2606890800355109062447637689632217823512477790727245638634932008506152918312912507323950995799225708132631390486053793492915672917753389356974609390368057736213 : Int) * 8970650327908499032630807415167994947522439194631365311719099653784385621885762635115827204150825723763685354234255669206147256409448775680000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P08LogY) * q11EdgeS000G008082P08LogP6) / ((1 : Rat) - (q11EdgeS000G008082P08LogY ^ 2))))) + ((q11EdgeS000G008082P08LogUp - q11EdgeS000G008082P08LogDown) / q11EdgeS000G008082P08LogDown)) + ((q11EdgeS000G008082P08LogK : Rat) * L2.hi)) = N3.frac (2606890800355109062447637689632217823512477790727245638634932008506152918312912507323950995799225708132631390486053793492915672917753389356974609390368057736213) (8970650327908499032630807415167994947522439194631365311719099653784385621885762635115827204150825723763685354234255669206147256409448775680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1794130065581699806526161483033598989504487838926273062343819930756877124377152527023165440830165144752737070846851133841229451281889755136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319520504293 : Int) * 1794130065581699806526161483033598989504487838926273062343819930756877124377152527023165440830165144752737070846851133841229451281889755136000000000000000000000 ≤ (521378154483092708067708703642536902857061028890137210292600904376258360272417301399311308263758918373790762100770332147910532856964748802567098734049967679279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 654170744862714808160217905307588449959602233686468792047831712630738894080847367225669071737903984028014387428819910063752875476490777688988879964242396053504 rfl
  have hInt115 : (521378154483092708067708703642536902857061028890137210292600904376258360272417301399311308263758918373790762100770332147910532856964748802567098734049967679279 : Int) * 1099511627776 < ((319520504293 : Int)+1) * 1794130065581699806526161483033598989504487838926273062343819930756877124377152527023165440830165144752737070846851133841229451281889755136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1139959320718984998365943577726010539544885605239804270295988218126138230296305159797496369092261160724722683418031223777476575805398977447011120035757603946495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P08LogY) * q11EdgeS000G008082P08LogP6) / ((1 : Rat) - (q11EdgeS000G008082P08LogY ^ 2))))) + ((q11EdgeS000G008082P08LogK : Rat) * L2.lo))) = N3.frac (319520504293) 1099511627776 := root129_rdn_cert (319520504293 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8970650327908499032630807415167994947522439194631365311719099653784385621885762635115827204150825723763685354234255669206147256409448775680000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319520507718 : Int)-1) * 8970650327908499032630807415167994947522439194631365311719099653784385621885762635115827204150825723763685354234255669206147256409448775680000000000000000000000 < (2606890800355109062447637689632217823512477790727245638634932008506152918312912507323950995799225708132631390486053793492915672917753389356974609390368057736213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7729258464212415383281545421943798810687705915102075824379458973949526501269959770150351327579084943548919131761694548687773259450624786945358177299105251852287 rfl
  have hInt119 : (2606890800355109062447637689632217823512477790727245638634932008506152918312912507323950995799225708132631390486053793492915672917753389356974609390368057736213 : Int) * 1099511627776 ≤ (319520507718 : Int) * 8970650327908499032630807415167994947522439194631365311719099653784385621885762635115827204150825723763685354234255669206147256409448775680000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1241391863696083649349261993224196136834733279529289487339640679834859120615802864965475876571740780214766222472561120518373996958823988734641822700894748147712 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P08LogY) * q11EdgeS000G008082P08LogP6) / ((1 : Rat) - (q11EdgeS000G008082P08LogY ^ 2))))) + ((q11EdgeS000G008082P08LogUp - q11EdgeS000G008082P08LogDown) / q11EdgeS000G008082P08LogDown)) + ((q11EdgeS000G008082P08LogK : Rat) * L2.hi))) = N3.frac (319520507718) 1099511627776 := root129_rup_cert (319520507718 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G008082P08LogPositive.lo = N3.frac (319520504293) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G008082P08LogPositive.hi = N3.frac (159760253859) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319520504293 : Int) * 1099511627776 = (319520504293 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P08LogY) * q11EdgeS000G008082P08LogP6) / ((1 : Rat) - (q11EdgeS000G008082P08LogY ^ 2))))) + ((q11EdgeS000G008082P08LogK : Rat) * L2.lo))) = q11EdgeS000G008082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319520507718 : Int) * 549755813888 = (159760253859 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G008082P08LogY * q11EdgeS000G008082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P08LogY) * q11EdgeS000G008082P08LogP6) / ((1 : Rat) - (q11EdgeS000G008082P08LogY ^ 2))))) + ((q11EdgeS000G008082P08LogUp - q11EdgeS000G008082P08LogDown) / q11EdgeS000G008082P08LogDown)) + ((q11EdgeS000G008082P08LogK : Rat) * L2.hi))) = q11EdgeS000G008082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G008082P08LogValue : QI := ⟨((319520504293 : Rat) / 1099511627776), ((159760253859 : Rat) / 549755813888)⟩
theorem q11EdgeS000G008082P08LogValue_exact : logI q11EdgeS000G008082P08LogArgument = q11EdgeS000G008082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G008082P08LogArgument q11EdgeS000G008082P08LogK q11EdgeS000G008082P08LogPositive q11EdgeS000G008082P08LogValue q11EdgeS000G008082P08LogK_exact q11EdgeS000G008082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P08LogArgument = N3.frac (33433655365087388160684753586436766837306641) (25002125246348756772881966719283316025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25002125246348756772881966719283316025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25002125246348756772881966719283316024999999 rfl
  have hInt7 : (0 : Int) * 25002125246348756772881966719283316025000000 < (33433655365087388160684753586436766837306641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33433655365087388160684753586436766837306640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G008082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082P08LogPositive.lo = N3.frac (319520504293) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G008082P08LogPositive.hi = N3.frac (159760253859) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G008082P08LogValue.lo = N3.frac (319520504293) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G008082P08LogValue.hi = N3.frac (159760253859) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319520504293 : Int) * 1099511627776 = (319520504293 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G008082P08LogPositive.lo = q11EdgeS000G008082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159760253859 : Int) * 549755813888 = (159760253859 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G008082P08LogPositive.hi = q11EdgeS000G008082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G008082P08AtanMagnitude : Rat := ((5781702429330222473879 : Rat) / 74648400950000000000)
def q11EdgeS000G008082P08AtanReduced : Rat := ((74648400950000000000 : Rat) / 5781702429330222473879)
def q11EdgeS000G008082P08AtanRatio : Rat := ((74648400950000000000 : Rat) / 5781702429330222473879)
def q11EdgeS000G008082P08AtanDown : Rat := ((7097977269 : Rat) / 549755813888)
def q11EdgeS000G008082P08AtanUp : Rat := ((14195954539 : Rat) / 1099511627776)
def q11EdgeS000G008082P08AtanIndex : Nat := 0
theorem q11EdgeS000G008082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G008082P08AtanArgument = q11EdgeS000G008082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G008082P08AtanArgument = N3.frac (5781702429330222473879) (74648400950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt5 : (0 : Int) * 74648400950000000000 ≤ (5781702429330222473879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781702429330222473879 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G008082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G008082P08AtanMagnitude = N3.frac (5781702429330222473879) (74648400950000000000) := rfl
  have hInt8 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5781702429330222473879 : Int) * 74648400950000000000 = (5781702429330222473879 : Int) * 74648400950000000000 := rfl
  have hBridge11 : q11EdgeS000G008082P08AtanArgument = q11EdgeS000G008082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G008082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G008082P08AtanMagnitude = q11EdgeS000G008082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G008082P08AtanMagnitude = N3.frac (5781702429330222473879) (74648400950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt5 : (1 : Int) * 74648400950000000000 < (5781702429330222473879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5707054028380222473878 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G008082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5781702429330222473879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5781702429330222473879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 74648400950000000000 * (5781702429330222473879 : Int) = (74648400950000000000 : Int) * 1 * (5781702429330222473879 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G008082P08AtanMagnitude) = N3.frac (74648400950000000000) (5781702429330222473879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G008082P08AtanReduced = N3.frac (74648400950000000000) (5781702429330222473879) := rfl
  have hInt14 : (5781702429330222473879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5781702429330222473879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (74648400950000000000 : Int) * 5781702429330222473879 = (74648400950000000000 : Int) * 5781702429330222473879 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G008082P08AtanMagnitude) = q11EdgeS000G008082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G008082P08AtanIndex_exact : atIdx q11EdgeS000G008082P08AtanReduced = q11EdgeS000G008082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G008082P08AtanReduced = N3.frac (74648400950000000000) (5781702429330222473879) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5781702429330222473879 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5781702429330222473878 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (74648400950000000000 : Int) * 8 < (1 : Int) * 5781702429330222473879 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5184515221730222473878 rfl
  have hBridge13 : q11EdgeS000G008082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G008082P08AtanIndex]
theorem q11EdgeS000G008082P08AtanRatio_exact : (q11EdgeS000G008082P08AtanReduced - (q11EdgeS000G008082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G008082P08AtanReduced * ((q11EdgeS000G008082P08AtanIndex : Rat) / 4)) = q11EdgeS000G008082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G008082P08AtanReduced = N3.frac (74648400950000000000) (5781702429330222473879) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G008082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G008082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G008082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G008082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5781702429330222473879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5781702429330222473879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((74648400950000000000 : Int) * 1 - (0 : Int) * 5781702429330222473879) * (5781702429330222473879 : Int) = (74648400950000000000 : Int) * 5781702429330222473879 * 1 := rfl
  have hBridge16 : (q11EdgeS000G008082P08AtanReduced - ((q11EdgeS000G008082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (74648400950000000000) (5781702429330222473879) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5781702429330222473879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74648400950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5781702429330222473879 * 1 := rfl
  have hBridge22 : (q11EdgeS000G008082P08AtanReduced * ((q11EdgeS000G008082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G008082P08AtanReduced * ((q11EdgeS000G008082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5781702429330222473879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5781702429330222473879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (74648400950000000000 : Int) * 1 * (5781702429330222473879 : Int) = (74648400950000000000 : Int) * 5781702429330222473879 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082P08AtanReduced - ((q11EdgeS000G008082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082P08AtanReduced * ((q11EdgeS000G008082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (74648400950000000000) (5781702429330222473879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G008082P08AtanRatio = N3.frac (74648400950000000000) (5781702429330222473879) := rfl
  have hInt35 : (5781702429330222473879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5781702429330222473879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (74648400950000000000 : Int) * 5781702429330222473879 = (74648400950000000000 : Int) * 5781702429330222473879 := rfl
  have hBridge38 : ((q11EdgeS000G008082P08AtanReduced - ((q11EdgeS000G008082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082P08AtanReduced * ((q11EdgeS000G008082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G008082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G008082P08AtanDown_exact : rdn q11EdgeS000G008082P08AtanRatio = q11EdgeS000G008082P08AtanDown := by
  have hBridge1 : q11EdgeS000G008082P08AtanRatio = N3.frac (74648400950000000000) (5781702429330222473879) := rfl
  have hInt2 : 0 < (5781702429330222473879 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14195954538 : Int) * 5781702429330222473879 ≤ (74648400950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394008758587823487098 rfl
  have hInt4 : (74648400950000000000 : Int) * 1099511627776 < ((14195954538 : Int)+1) * 5781702429330222473879 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5387693670742398986780 rfl
  have hBridge5 : (rdn q11EdgeS000G008082P08AtanRatio) = N3.frac (14195954538) 1099511627776 := root129_rdn_cert (14195954538 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082P08AtanDown = N3.frac (7097977269) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14195954538 : Int) * 549755813888 = (7097977269 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G008082P08AtanRatio) = q11EdgeS000G008082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G008082P08AtanUp_exact : rup q11EdgeS000G008082P08AtanRatio = q11EdgeS000G008082P08AtanUp := by
  have hBridge1 : q11EdgeS000G008082P08AtanRatio = N3.frac (74648400950000000000) (5781702429330222473879) := rfl
  have hInt2 : 0 < (5781702429330222473879 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14195954539 : Int)-1) * 5781702429330222473879 < (74648400950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394008758587823487097 rfl
  have hInt4 : (74648400950000000000 : Int) * 1099511627776 ≤ (14195954539 : Int) * 5781702429330222473879 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5387693670742398986781 rfl
  have hBridge5 : (rup q11EdgeS000G008082P08AtanRatio) = N3.frac (14195954539) 1099511627776 := root129_rup_cert (14195954539 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082P08AtanUp = N3.frac (14195954539) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14195954539 : Int) * 1099511627776 = (14195954539 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G008082P08AtanRatio) = q11EdgeS000G008082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G008082P08AtanH0 : Rat := ((970811491070266572907447731888781711713157196328851923009081829006143590577682274651214532619311892216871994713424270293 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G008082P08AtanH1 : Rat := ((3212002999298064546717109752626361023012204226200993823551419659587261228710329303771015018004681 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G008082P08AtanH2 : Rat := ((2125484796506198188420608549728698069777607292136409731595593351511901413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G008082P08AtanH3 : Rat := ((1004652119631555111416619987002433437332927925591 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G008082P08AtanH4 : Rat := ((3324092572408429064156735 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G008082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082P08AtanP1 : Rat := ((50381281311240698361 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G008082P08AtanP2 : Rat := ((2538273506562371262394333198242988086321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G008082P08AtanP3 : Rat := ((127881471578988189410710381780078130646664827358950991219881 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G008082P08AtanP4 : Rat := ((6442832394116436188058881600039840780408780079599155156572763179209941747315041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G008082P08AtanP5 : Rat := ((324598151289154572076836545157275867738047173975163362336397598555530544373878941815982957519347801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G008082P08AtanP6 : Rat := ((16353670773207564042163857031108621153426442718420664217167173303192651643570015497406269011271545748909086752489654161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G008082P08AtanH6_exact : hsum (-q11EdgeS000G008082P08AtanDown ^ 2) 6 0 = q11EdgeS000G008082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G008082P08AtanDown = N3.frac (7097977269) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7097977269 : Int) * (7097977269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50381281311240698361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P08AtanDown ^ 2) = (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) := pow_two q11EdgeS000G008082P08AtanDown
  have hBridge8 : (q11EdgeS000G008082P08AtanDown ^ 2) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P08AtanDown ^ 2)) = N3.frac (-50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G008082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G008082P08AtanH5_exact : hsum (-q11EdgeS000G008082P08AtanDown ^ 2) 5 1 = q11EdgeS000G008082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G008082P08AtanDown = N3.frac (7097977269) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7097977269 : Int) * (7097977269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50381281311240698361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P08AtanDown ^ 2) = (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) := pow_two q11EdgeS000G008082P08AtanDown
  have hBridge8 : (q11EdgeS000G008082P08AtanDown ^ 2) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P08AtanDown ^ 2)) = N3.frac (-50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-50381281311240698361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P08AtanDown ^ 2)) * q11EdgeS000G008082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082P08AtanDown ^ 2)) * q11EdgeS000G008082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082P08AtanDown ^ 2)) * q11EdgeS000G008082P08AtanH6)) = q11EdgeS000G008082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P08AtanDown ^ 2) 5 0 q11EdgeS000G008082P08AtanH6 q11EdgeS000G008082P08AtanH5 q11EdgeS000G008082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8d94c72a5500b535 : q11EdgeS000G008082P08AtanH4 = N3.frac (3324092572408429064156735) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G008082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P08AtanH4_exact : hsum (-q11EdgeS000G008082P08AtanDown ^ 2) 4 2 = q11EdgeS000G008082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G008082P08AtanDown = N3.frac (7097977269) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7097977269 : Int) * (7097977269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50381281311240698361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P08AtanDown ^ 2) = (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) := pow_two q11EdgeS000G008082P08AtanDown
  have hBridge8 : (q11EdgeS000G008082P08AtanDown ^ 2) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P08AtanDown ^ 2)) = N3.frac (-50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P08AtanH4 = N3.frac (3324092572408429064156735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8d94c72a5500b535
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-50381281311240698361 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-50381281311240698361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P08AtanDown ^ 2)) * q11EdgeS000G008082P08AtanH5) = N3.frac (-50381281311240698361) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-50381281311240698361 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324092572408429064156735 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082P08AtanDown ^ 2)) * q11EdgeS000G008082P08AtanH5)) = N3.frac (3324092572408429064156735) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324092572408429064156735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324092572408429064156735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082P08AtanDown ^ 2)) * q11EdgeS000G008082P08AtanH5)) = q11EdgeS000G008082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P08AtanDown ^ 2) 4 1 q11EdgeS000G008082P08AtanH5 q11EdgeS000G008082P08AtanH4 q11EdgeS000G008082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a6121f3cb03d84b1 : q11EdgeS000G008082P08AtanH3 = N3.frac (1004652119631555111416619987002433437332927925591) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G008082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P08AtanH3_exact : hsum (-q11EdgeS000G008082P08AtanDown ^ 2) 3 3 = q11EdgeS000G008082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G008082P08AtanDown = N3.frac (7097977269) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7097977269 : Int) * (7097977269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50381281311240698361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P08AtanDown ^ 2) = (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) := pow_two q11EdgeS000G008082P08AtanDown
  have hBridge8 : (q11EdgeS000G008082P08AtanDown ^ 2) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P08AtanDown ^ 2)) = N3.frac (-50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P08AtanH3 = N3.frac (1004652119631555111416619987002433437332927925591) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a6121f3cb03d84b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P08AtanH4 = N3.frac (3324092572408429064156735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8d94c72a5500b535
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-50381281311240698361 : Int) * (3324092572408429064156735 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-18608004777234978344762212858734097217956815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P08AtanDown ^ 2)) * q11EdgeS000G008082P08AtanH4) = N3.frac (-18608004777234978344762212858734097217956815) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-18608004777234978344762212858734097217956815 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004652119631555111416619987002433437332927925591 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082P08AtanDown ^ 2)) * q11EdgeS000G008082P08AtanH4)) = N3.frac (1004652119631555111416619987002433437332927925591) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004652119631555111416619987002433437332927925591 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004652119631555111416619987002433437332927925591 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082P08AtanDown ^ 2)) * q11EdgeS000G008082P08AtanH4)) = q11EdgeS000G008082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P08AtanDown ^ 2) 3 2 q11EdgeS000G008082P08AtanH4 q11EdgeS000G008082P08AtanH3 q11EdgeS000G008082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4b1078a8354198a0 : q11EdgeS000G008082P08AtanH2 = N3.frac (2125484796506198188420608549728698069777607292136409731595593351511901413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G008082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P08AtanH2_exact : hsum (-q11EdgeS000G008082P08AtanDown ^ 2) 2 4 = q11EdgeS000G008082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G008082P08AtanDown = N3.frac (7097977269) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7097977269 : Int) * (7097977269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50381281311240698361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P08AtanDown ^ 2) = (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) := pow_two q11EdgeS000G008082P08AtanDown
  have hBridge8 : (q11EdgeS000G008082P08AtanDown ^ 2) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P08AtanDown ^ 2)) = N3.frac (-50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P08AtanH2 = N3.frac (2125484796506198188420608549728698069777607292136409731595593351511901413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4b1078a8354198a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P08AtanH3 = N3.frac (1004652119631555111416619987002433437332927925591) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a6121f3cb03d84b1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-50381281311240698361 : Int) * (1004652119631555111416619987002433437332927925591 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-50615661059091621859251170525153915466854258413865478892821883656351 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P08AtanDown ^ 2)) * q11EdgeS000G008082P08AtanH3) = N3.frac (-50615661059091621859251170525153915466854258413865478892821883656351) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-50615661059091621859251170525153915466854258413865478892821883656351 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125484796506198188420608549728698069777607292136409731595593351511901413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082P08AtanDown ^ 2)) * q11EdgeS000G008082P08AtanH3)) = N3.frac (2125484796506198188420608549728698069777607292136409731595593351511901413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125484796506198188420608549728698069777607292136409731595593351511901413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125484796506198188420608549728698069777607292136409731595593351511901413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082P08AtanDown ^ 2)) * q11EdgeS000G008082P08AtanH3)) = q11EdgeS000G008082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P08AtanDown ^ 2) 2 3 q11EdgeS000G008082P08AtanH3 q11EdgeS000G008082P08AtanH2 q11EdgeS000G008082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2c67445b801120af : q11EdgeS000G008082P08AtanH1 = N3.frac (3212002999298064546717109752626361023012204226200993823551419659587261228710329303771015018004681) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G008082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P08AtanH1_exact : hsum (-q11EdgeS000G008082P08AtanDown ^ 2) 1 5 = q11EdgeS000G008082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G008082P08AtanDown = N3.frac (7097977269) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7097977269 : Int) * (7097977269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50381281311240698361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P08AtanDown ^ 2) = (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) := pow_two q11EdgeS000G008082P08AtanDown
  have hBridge8 : (q11EdgeS000G008082P08AtanDown ^ 2) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P08AtanDown ^ 2)) = N3.frac (-50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P08AtanH1 = N3.frac (3212002999298064546717109752626361023012204226200993823551419659587261228710329303771015018004681) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2c67445b801120af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P08AtanH2 = N3.frac (2125484796506198188420608549728698069777607292136409731595593351511901413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4b1078a8354198a0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-50381281311240698361 : Int) * (2125484796506198188420608549728698069777607292136409731595593351511901413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-107084647455543961592786722563987279839790624813668750582794475541301921487382803985102684093 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P08AtanDown ^ 2)) * q11EdgeS000G008082P08AtanH2) = N3.frac (-107084647455543961592786722563987279839790624813668750582794475541301921487382803985102684093) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-107084647455543961592786722563987279839790624813668750582794475541301921487382803985102684093 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212002999298064546717109752626361023012204226200993823551419659587261228710329303771015018004681 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082P08AtanDown ^ 2)) * q11EdgeS000G008082P08AtanH2)) = N3.frac (3212002999298064546717109752626361023012204226200993823551419659587261228710329303771015018004681) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212002999298064546717109752626361023012204226200993823551419659587261228710329303771015018004681 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212002999298064546717109752626361023012204226200993823551419659587261228710329303771015018004681 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082P08AtanDown ^ 2)) * q11EdgeS000G008082P08AtanH2)) = q11EdgeS000G008082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P08AtanDown ^ 2) 1 4 q11EdgeS000G008082P08AtanH2 q11EdgeS000G008082P08AtanH1 q11EdgeS000G008082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_10d1d270e426b2cd : q11EdgeS000G008082P08AtanH0 = N3.frac (970811491070266572907447731888781711713157196328851923009081829006143590577682274651214532619311892216871994713424270293) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G008082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P08AtanH0_exact : hsum (-q11EdgeS000G008082P08AtanDown ^ 2) 0 6 = q11EdgeS000G008082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G008082P08AtanDown = N3.frac (7097977269) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7097977269 : Int) * (7097977269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50381281311240698361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P08AtanDown ^ 2) = (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) := pow_two q11EdgeS000G008082P08AtanDown
  have hBridge8 : (q11EdgeS000G008082P08AtanDown ^ 2) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P08AtanDown ^ 2)) = N3.frac (-50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P08AtanH0 = N3.frac (970811491070266572907447731888781711713157196328851923009081829006143590577682274651214532619311892216871994713424270293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_10d1d270e426b2cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P08AtanH1 = N3.frac (3212002999298064546717109752626361023012204226200993823551419659587261228710329303771015018004681) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2c67445b801120af
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-50381281311240698361 : Int) * (3212002999298064546717109752626361023012204226200993823551419659587261228710329303771015018004681 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-53941608893394883107816178756932444007579295416682889164120474470993872008994814032987901052429172603318967735675947 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P08AtanDown ^ 2)) * q11EdgeS000G008082P08AtanH1) = N3.frac (-53941608893394883107816178756932444007579295416682889164120474470993872008994814032987901052429172603318967735675947) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-53941608893394883107816178756932444007579295416682889164120474470993872008994814032987901052429172603318967735675947 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970811491070266572907447731888781711713157196328851923009081829006143590577682274651214532619311892216871994713424270293 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082P08AtanDown ^ 2)) * q11EdgeS000G008082P08AtanH1)) = N3.frac (970811491070266572907447731888781711713157196328851923009081829006143590577682274651214532619311892216871994713424270293) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970811491070266572907447731888781711713157196328851923009081829006143590577682274651214532619311892216871994713424270293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970811491070266572907447731888781711713157196328851923009081829006143590577682274651214532619311892216871994713424270293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082P08AtanDown ^ 2)) * q11EdgeS000G008082P08AtanH1)) = q11EdgeS000G008082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P08AtanDown ^ 2) 0 5 q11EdgeS000G008082P08AtanH1 q11EdgeS000G008082P08AtanH0 q11EdgeS000G008082P08AtanH1_exact hBridge33
theorem q11EdgeS000G008082P08AtanP0_exact : (q11EdgeS000G008082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G008082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G008082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ea267f05231a66b0 : q11EdgeS000G008082P08AtanP1 = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G008082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P08AtanP1_exact : (q11EdgeS000G008082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G008082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G008082P08AtanP1 = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ea267f05231a66b0
  have hBridge2 : q11EdgeS000G008082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082P08AtanDown = N3.frac (7097977269) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7097977269 : Int) * (7097977269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50381281311240698361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P08AtanDown ^ 2) = (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) := pow_two q11EdgeS000G008082P08AtanDown
  have hBridge10 : (q11EdgeS000G008082P08AtanDown ^ 2) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (50381281311240698361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50381281311240698361 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P08AtanP0 * (q11EdgeS000G008082P08AtanDown ^ 2)) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50381281311240698361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (50381281311240698361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P08AtanP0 * (q11EdgeS000G008082P08AtanDown ^ 2)) = q11EdgeS000G008082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P08AtanDown ^ 2) 0 q11EdgeS000G008082P08AtanP0 q11EdgeS000G008082P08AtanP1 q11EdgeS000G008082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3f3aca10c15a2a5f : q11EdgeS000G008082P08AtanP2 = N3.frac (2538273506562371262394333198242988086321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G008082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P08AtanP2_exact : (q11EdgeS000G008082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G008082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G008082P08AtanP2 = N3.frac (2538273506562371262394333198242988086321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3f3aca10c15a2a5f
  have hBridge2 : q11EdgeS000G008082P08AtanP1 = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ea267f05231a66b0
  have hBridge3 : q11EdgeS000G008082P08AtanDown = N3.frac (7097977269) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7097977269 : Int) * (7097977269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50381281311240698361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P08AtanDown ^ 2) = (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) := pow_two q11EdgeS000G008082P08AtanDown
  have hBridge10 : (q11EdgeS000G008082P08AtanDown ^ 2) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50381281311240698361 : Int) * (50381281311240698361 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2538273506562371262394333198242988086321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P08AtanP1 * (q11EdgeS000G008082P08AtanDown ^ 2)) = N3.frac (2538273506562371262394333198242988086321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2538273506562371262394333198242988086321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2538273506562371262394333198242988086321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P08AtanP1 * (q11EdgeS000G008082P08AtanDown ^ 2)) = q11EdgeS000G008082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P08AtanDown ^ 2) 1 q11EdgeS000G008082P08AtanP1 q11EdgeS000G008082P08AtanP2 q11EdgeS000G008082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ab27f1197758d63b : q11EdgeS000G008082P08AtanP3 = N3.frac (127881471578988189410710381780078130646664827358950991219881) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G008082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P08AtanP3_exact : (q11EdgeS000G008082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G008082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G008082P08AtanP3 = N3.frac (127881471578988189410710381780078130646664827358950991219881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ab27f1197758d63b
  have hBridge2 : q11EdgeS000G008082P08AtanP2 = N3.frac (2538273506562371262394333198242988086321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3f3aca10c15a2a5f
  have hBridge3 : q11EdgeS000G008082P08AtanDown = N3.frac (7097977269) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7097977269 : Int) * (7097977269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50381281311240698361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P08AtanDown ^ 2) = (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) := pow_two q11EdgeS000G008082P08AtanDown
  have hBridge10 : (q11EdgeS000G008082P08AtanDown ^ 2) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2538273506562371262394333198242988086321 : Int) * (50381281311240698361 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (127881471578988189410710381780078130646664827358950991219881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P08AtanP2 * (q11EdgeS000G008082P08AtanDown ^ 2)) = N3.frac (127881471578988189410710381780078130646664827358950991219881) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127881471578988189410710381780078130646664827358950991219881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (127881471578988189410710381780078130646664827358950991219881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P08AtanP2 * (q11EdgeS000G008082P08AtanDown ^ 2)) = q11EdgeS000G008082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P08AtanDown ^ 2) 2 q11EdgeS000G008082P08AtanP2 q11EdgeS000G008082P08AtanP3 q11EdgeS000G008082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_693762e0f4b121de : q11EdgeS000G008082P08AtanP4 = N3.frac (6442832394116436188058881600039840780408780079599155156572763179209941747315041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G008082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P08AtanP4_exact : (q11EdgeS000G008082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G008082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G008082P08AtanP4 = N3.frac (6442832394116436188058881600039840780408780079599155156572763179209941747315041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_693762e0f4b121de
  have hBridge2 : q11EdgeS000G008082P08AtanP3 = N3.frac (127881471578988189410710381780078130646664827358950991219881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ab27f1197758d63b
  have hBridge3 : q11EdgeS000G008082P08AtanDown = N3.frac (7097977269) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7097977269 : Int) * (7097977269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50381281311240698361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P08AtanDown ^ 2) = (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) := pow_two q11EdgeS000G008082P08AtanDown
  have hBridge10 : (q11EdgeS000G008082P08AtanDown ^ 2) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127881471578988189410710381780078130646664827358950991219881 : Int) * (50381281311240698361 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6442832394116436188058881600039840780408780079599155156572763179209941747315041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P08AtanP3 * (q11EdgeS000G008082P08AtanDown ^ 2)) = N3.frac (6442832394116436188058881600039840780408780079599155156572763179209941747315041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6442832394116436188058881600039840780408780079599155156572763179209941747315041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6442832394116436188058881600039840780408780079599155156572763179209941747315041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P08AtanP3 * (q11EdgeS000G008082P08AtanDown ^ 2)) = q11EdgeS000G008082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P08AtanDown ^ 2) 3 q11EdgeS000G008082P08AtanP3 q11EdgeS000G008082P08AtanP4 q11EdgeS000G008082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5ebd40886ace9699 : q11EdgeS000G008082P08AtanP5 = N3.frac (324598151289154572076836545157275867738047173975163362336397598555530544373878941815982957519347801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G008082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P08AtanP5_exact : (q11EdgeS000G008082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G008082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G008082P08AtanP5 = N3.frac (324598151289154572076836545157275867738047173975163362336397598555530544373878941815982957519347801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5ebd40886ace9699
  have hBridge2 : q11EdgeS000G008082P08AtanP4 = N3.frac (6442832394116436188058881600039840780408780079599155156572763179209941747315041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_693762e0f4b121de
  have hBridge3 : q11EdgeS000G008082P08AtanDown = N3.frac (7097977269) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7097977269 : Int) * (7097977269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50381281311240698361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P08AtanDown ^ 2) = (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) := pow_two q11EdgeS000G008082P08AtanDown
  have hBridge10 : (q11EdgeS000G008082P08AtanDown ^ 2) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6442832394116436188058881600039840780408780079599155156572763179209941747315041 : Int) * (50381281311240698361 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (324598151289154572076836545157275867738047173975163362336397598555530544373878941815982957519347801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P08AtanP4 * (q11EdgeS000G008082P08AtanDown ^ 2)) = N3.frac (324598151289154572076836545157275867738047173975163362336397598555530544373878941815982957519347801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (324598151289154572076836545157275867738047173975163362336397598555530544373878941815982957519347801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (324598151289154572076836545157275867738047173975163362336397598555530544373878941815982957519347801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P08AtanP4 * (q11EdgeS000G008082P08AtanDown ^ 2)) = q11EdgeS000G008082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P08AtanDown ^ 2) 4 q11EdgeS000G008082P08AtanP4 q11EdgeS000G008082P08AtanP5 q11EdgeS000G008082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f92143c71b1f95d5 : q11EdgeS000G008082P08AtanP6 = N3.frac (16353670773207564042163857031108621153426442718420664217167173303192651643570015497406269011271545748909086752489654161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G008082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P08AtanP6_exact : (q11EdgeS000G008082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G008082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G008082P08AtanP6 = N3.frac (16353670773207564042163857031108621153426442718420664217167173303192651643570015497406269011271545748909086752489654161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f92143c71b1f95d5
  have hBridge2 : q11EdgeS000G008082P08AtanP5 = N3.frac (324598151289154572076836545157275867738047173975163362336397598555530544373878941815982957519347801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5ebd40886ace9699
  have hBridge3 : q11EdgeS000G008082P08AtanDown = N3.frac (7097977269) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7097977269 : Int) * (7097977269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (50381281311240698361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P08AtanDown ^ 2) = (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanDown) := pow_two q11EdgeS000G008082P08AtanDown
  have hBridge10 : (q11EdgeS000G008082P08AtanDown ^ 2) = N3.frac (50381281311240698361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (324598151289154572076836545157275867738047173975163362336397598555530544373878941815982957519347801 : Int) * (50381281311240698361 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (16353670773207564042163857031108621153426442718420664217167173303192651643570015497406269011271545748909086752489654161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P08AtanP5 * (q11EdgeS000G008082P08AtanDown ^ 2)) = N3.frac (16353670773207564042163857031108621153426442718420664217167173303192651643570015497406269011271545748909086752489654161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16353670773207564042163857031108621153426442718420664217167173303192651643570015497406269011271545748909086752489654161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (16353670773207564042163857031108621153426442718420664217167173303192651643570015497406269011271545748909086752489654161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P08AtanP5 * (q11EdgeS000G008082P08AtanDown ^ 2)) = q11EdgeS000G008082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P08AtanDown ^ 2) 5 q11EdgeS000G008082P08AtanP5 q11EdgeS000G008082P08AtanP6 q11EdgeS000G008082P08AtanP5_exact hBridge19
def q11EdgeS000G008082P08AtanSeries : QI := ⟨((27074006356612669516991053410656464260843868399129207111639577659093030289966593988352739231342101556367487486609919790404807601268285719206151210595812859 : Rat) / (5005 * 2 ^ 507)), ((27074006358519938986514035993592473244643467344699133464418789932251231005314918006232429934035036334122767073192771780842091973874926625103242315959335429 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G008082P08AtanShifted : QI := ⟨((27074006356612669516991053410656464260843868399129207111639577659093030289966593988352739231342101556367487486609919790404807601268285719206151210595812859 : Rat) / (5005 * 2 ^ 507)), ((27074006358519938986514035993592473244643467344699133464418789932251231005314918006232429934035036334122767073192771780842091973874926625103242315959335429 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G008082P08AtanPositive : QI := ⟨((62312849585644947941010313075861141979785246945975777928917338622942371110510474000046886324669605854661393554726742669884394683887868971284577363944568866396290879264719 : Rat) / (95462799072265625 * 2 ^ 507)), ((62312849585681326219361301604649688172370731416008433491454714265242849966578535884510486988414272684952328505485127149151953823124396248760960874944845482703137916381233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G008082P08AtanValue : QI := ⟨((1712913660371 : Rat) / 1099511627776), ((1712913660373 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1d69f827699b3971 : q11EdgeS000G008082P08AtanSeries.lo = N3.frac (27074006356612669516991053410656464260843868399129207111639577659093030289966593988352739231342101556367487486609919790404807601268285719206151210595812859) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2a90f32f971b78c : q11EdgeS000G008082P08AtanSeries.hi = N3.frac (27074006358519938986514035993592473244643467344699133464418789932251231005314918006232429934035036334122767073192771780842091973874926625103242315959335429) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P08AtanSeries_exact : atser q11EdgeS000G008082P08AtanRatio = q11EdgeS000G008082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G008082P08AtanRatio q11EdgeS000G008082P08AtanDown q11EdgeS000G008082P08AtanUp q11EdgeS000G008082P08AtanH0 q11EdgeS000G008082P08AtanP6 q11EdgeS000G008082P08AtanSeries
    q11EdgeS000G008082P08AtanDown_exact q11EdgeS000G008082P08AtanUp_exact q11EdgeS000G008082P08AtanH0_exact q11EdgeS000G008082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P08AtanDown = N3.frac (7097977269) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G008082P08AtanUp = N3.frac (14195954539) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G008082P08AtanH0 = N3.frac (970811491070266572907447731888781711713157196328851923009081829006143590577682274651214532619311892216871994713424270293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_10d1d270e426b2cd
  have hBridge7 : q11EdgeS000G008082P08AtanP6 = N3.frac (16353670773207564042163857031108621153426442718420664217167173303192651643570015497406269011271545748909086752489654161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f92143c71b1f95d5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (7097977269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7097977269 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G008082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (7097977269 : Int) * (970811491070266572907447731888781711713157196328851923009081829006143590577682274651214532619311892216871994713424270293 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (6890797896100748616267595241752179025842900827765961198385400902846552067270431364178535655774334841376735436758573639692625969817 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanH0) = N3.frac (6890797896100748616267595241752179025842900827765961198385400902846552067270431364178535655774334841376735436758573639692625969817) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7097977269 : Int) * (16353670773207564042163857031108621153426442718420664217167173303192651643570015497406269011271545748909086752489654161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (116077983412936943790140814780174818816953451878880442193334275679045086493895460010567425900104536512250279316720594392449266309 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanP6) = N3.frac (116077983412936943790140814780174818816953451878880442193334275679045086493895460010567425900104536512250279316720594392449266309) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (116077983412936943790140814780174818816953451878880442193334275679045086493895460010567425900104536512250279316720594392449266309 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (116077983412936943790140814780174818816953451878880442193334275679045086493895460010567425900104536512250279316720594392449266309 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanP6) / (13 : Rat)) = N3.frac (116077983412936943790140814780174818816953451878880442193334275679045086493895460010567425900104536512250279316720594392449266309) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6890797896100748616267595241752179025842900827765961198385400902846552067270431364178535655774334841376735436758573639692625969817 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (116077983412936943790140814780174818816953451878880442193334275679045086493895460010567425900104536512250279316720594392449266309 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (27074006356612669516991053410656464260843868399129207111639577659093030289966593988352739231342101556367487486609919790404807601268285719206151210595812859 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanH0) - ((q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanP6) / (13 : Rat))) = N3.frac (27074006356612669516991053410656464260843868399129207111639577659093030289966593988352739231342101556367487486609919790404807601268285719206151210595812859) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6890797896100748616267595241752179025842900827765961198385400902846552067270431364178535655774334841376735436758573639692625969817 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (116077983412936943790140814780174818816953451878880442193334275679045086493895460010567425900104536512250279316720594392449266309 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (27074006356612669516991142790703692222290586807556587846250066713250977027907082855745012096058701855871695623527862870897922033983359594063833396530870789 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanH0) + ((q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanP6) / (13 : Rat))) = N3.frac (27074006356612669516991142790703692222290586807556587846250066713250977027907082855745012096058701855871695623527862870897922033983359594063833396530870789) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14195954539 : Int) * 549755813888 - (7097977269 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G008082P08AtanUp - q11EdgeS000G008082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((27074006356612669516991142790703692222290586807556587846250066713250977027907082855745012096058701855871695623527862870897922033983359594063833396530870789 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (27074006358519938986514035993592473244643467344699133464418789932251231005314918006232429934035036334122767073192771780842091973874926625103242315959335429 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanH0) + ((q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G008082P08AtanUp - q11EdgeS000G008082P08AtanDown)) = N3.frac (27074006358519938986514035993592473244643467344699133464418789932251231005314918006232429934035036334122767073192771780842091973874926625103242315959335429) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G008082P08AtanSeries.lo = N3.frac (27074006356612669516991053410656464260843868399129207111639577659093030289966593988352739231342101556367487486609919790404807601268285719206151210595812859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d69f827699b3971
  have hBridge52 : q11EdgeS000G008082P08AtanSeries.hi = N3.frac (27074006358519938986514035993592473244643467344699133464418789932251231005314918006232429934035036334122767073192771780842091973874926625103242315959335429) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2a90f32f971b78c
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (27074006356612669516991053410656464260843868399129207111639577659093030289966593988352739231342101556367487486609919790404807601268285719206151210595812859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (27074006356612669516991053410656464260843868399129207111639577659093030289966593988352739231342101556367487486609919790404807601268285719206151210595812859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanH0) - ((q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanP6) / (13 : Rat))) = q11EdgeS000G008082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (27074006358519938986514035993592473244643467344699133464418789932251231005314918006232429934035036334122767073192771780842091973874926625103242315959335429 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (27074006358519938986514035993592473244643467344699133464418789932251231005314918006232429934035036334122767073192771780842091973874926625103242315959335429 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanH0) + ((q11EdgeS000G008082P08AtanDown * q11EdgeS000G008082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G008082P08AtanUp - q11EdgeS000G008082P08AtanDown)) = q11EdgeS000G008082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d83f2db48429bfc0 : q11EdgeS000G008082P08AtanShifted.lo = N3.frac (27074006356612669516991053410656464260843868399129207111639577659093030289966593988352739231342101556367487486609919790404807601268285719206151210595812859) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d91b85be768ecfcb : q11EdgeS000G008082P08AtanShifted.hi = N3.frac (27074006358519938986514035993592473244643467344699133464418789932251231005314918006232429934035036334122767073192771780842091973874926625103242315959335429) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P08AtanShifted_exact : atanS q11EdgeS000G008082P08AtanReduced = q11EdgeS000G008082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G008082P08AtanReduced q11EdgeS000G008082P08AtanRatio q11EdgeS000G008082P08AtanIndex q11EdgeS000G008082P08AtanSeries q11EdgeS000G008082P08AtanShifted
    q11EdgeS000G008082P08AtanIndex_exact q11EdgeS000G008082P08AtanRatio_exact q11EdgeS000G008082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P08AtanSeries.lo = N3.frac (27074006356612669516991053410656464260843868399129207111639577659093030289966593988352739231342101556367487486609919790404807601268285719206151210595812859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d69f827699b3971
  have hBridge5 : q11EdgeS000G008082P08AtanSeries.hi = N3.frac (27074006358519938986514035993592473244643467344699133464418789932251231005314918006232429934035036334122767073192771780842091973874926625103242315959335429) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2a90f32f971b78c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (27074006356612669516991053410656464260843868399129207111639577659093030289966593988352739231342101556367487486609919790404807601268285719206151210595812859 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (27074006356612669516991053410656464260843868399129207111639577659093030289966593988352739231342101556367487486609919790404807601268285719206151210595812859 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G008082P08AtanSeries.lo) = N3.frac (27074006356612669516991053410656464260843868399129207111639577659093030289966593988352739231342101556367487486609919790404807601268285719206151210595812859) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (27074006358519938986514035993592473244643467344699133464418789932251231005314918006232429934035036334122767073192771780842091973874926625103242315959335429 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (27074006358519938986514035993592473244643467344699133464418789932251231005314918006232429934035036334122767073192771780842091973874926625103242315959335429 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G008082P08AtanSeries.hi) = N3.frac (27074006358519938986514035993592473244643467344699133464418789932251231005314918006232429934035036334122767073192771780842091973874926625103242315959335429) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G008082P08AtanShifted.lo = N3.frac (27074006356612669516991053410656464260843868399129207111639577659093030289966593988352739231342101556367487486609919790404807601268285719206151210595812859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d83f2db48429bfc0
  have hBridge17 : q11EdgeS000G008082P08AtanShifted.hi = N3.frac (27074006358519938986514035993592473244643467344699133464418789932251231005314918006232429934035036334122767073192771780842091973874926625103242315959335429) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d91b85be768ecfcb
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (27074006356612669516991053410656464260843868399129207111639577659093030289966593988352739231342101556367487486609919790404807601268285719206151210595812859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (27074006356612669516991053410656464260843868399129207111639577659093030289966593988352739231342101556367487486609919790404807601268285719206151210595812859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G008082P08AtanSeries.lo) = q11EdgeS000G008082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (27074006358519938986514035993592473244643467344699133464418789932251231005314918006232429934035036334122767073192771780842091973874926625103242315959335429 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (27074006358519938986514035993592473244643467344699133464418789932251231005314918006232429934035036334122767073192771780842091973874926625103242315959335429 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G008082P08AtanSeries.hi) = q11EdgeS000G008082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G008082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fbbddac293a1c672 : q11EdgeS000G008082P08AtanPositive.lo = N3.frac (62312849585644947941010313075861141979785246945975777928917338622942371110510474000046886324669605854661393554726742669884394683887868971284577363944568866396290879264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9bcef28a18f79343 : q11EdgeS000G008082P08AtanPositive.hi = N3.frac (62312849585681326219361301604649688172370731416008433491454714265242849966578535884510486988414272684952328505485127149151953823124396248760960874944845482703137916381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P08AtanPositive_exact : atanP q11EdgeS000G008082P08AtanMagnitude = q11EdgeS000G008082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G008082P08AtanMagnitude q11EdgeS000G008082P08AtanReduced q11EdgeS000G008082P08AtanShifted q11EdgeS000G008082P08AtanPositive
    q11EdgeS000G008082P08AtanReduced_exact q11EdgeS000G008082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P08AtanMagnitude = N3.frac (5781702429330222473879) (74648400950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt7 : (1 : Int) * 74648400950000000000 < (5781702429330222473879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5707054028380222473878 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G008082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G008082P08AtanShifted.lo = N3.frac (27074006356612669516991053410656464260843868399129207111639577659093030289966593988352739231342101556367487486609919790404807601268285719206151210595812859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d83f2db48429bfc0
  have hBridge24 : q11EdgeS000G008082P08AtanShifted.hi = N3.frac (27074006358519938986514035993592473244643467344699133464418789932251231005314918006232429934035036334122767073192771780842091973874926625103242315959335429) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d91b85be768ecfcb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (27074006358519938986514035993592473244643467344699133464418789932251231005314918006232429934035036334122767073192771780842091973874926625103242315959335429 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62312849585644947941010313075861141979785246945975777928917338622942371110510474000046886324669605854661393554726742669884394683887868971284577363944568866396290879264719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082P08AtanShifted.hi) = N3.frac (62312849585644947941010313075861141979785246945975777928917338622942371110510474000046886324669605854661393554726742669884394683887868971284577363944568866396290879264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (27074006356612669516991053410656464260843868399129207111639577659093030289966593988352739231342101556367487486609919790404807601268285719206151210595812859 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62312849585681326219361301604649688172370731416008433491454714265242849966578535884510486988414272684952328505485127149151953823124396248760960874944845482703137916381233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082P08AtanShifted.lo) = N3.frac (62312849585681326219361301604649688172370731416008433491454714265242849966578535884510486988414272684952328505485127149151953823124396248760960874944845482703137916381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G008082P08AtanPositive.lo = N3.frac (62312849585644947941010313075861141979785246945975777928917338622942371110510474000046886324669605854661393554726742669884394683887868971284577363944568866396290879264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fbbddac293a1c672
  have hBridge46 : q11EdgeS000G008082P08AtanPositive.hi = N3.frac (62312849585681326219361301604649688172370731416008433491454714265242849966578535884510486988414272684952328505485127149151953823124396248760960874944845482703137916381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9bcef28a18f79343
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62312849585644947941010313075861141979785246945975777928917338622942371110510474000046886324669605854661393554726742669884394683887868971284577363944568866396290879264719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62312849585644947941010313075861141979785246945975777928917338622942371110510474000046886324669605854661393554726742669884394683887868971284577363944568866396290879264719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082P08AtanShifted.hi) = q11EdgeS000G008082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62312849585681326219361301604649688172370731416008433491454714265242849966578535884510486988414272684952328505485127149151953823124396248760960874944845482703137916381233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62312849585681326219361301604649688172370731416008433491454714265242849966578535884510486988414272684952328505485127149151953823124396248760960874944845482703137916381233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082P08AtanShifted.lo) = q11EdgeS000G008082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G008082P08AtanValue_exact : atanI q11EdgeS000G008082P08AtanArgument = q11EdgeS000G008082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G008082P08AtanArgument q11EdgeS000G008082P08AtanMagnitude q11EdgeS000G008082P08AtanPositive q11EdgeS000G008082P08AtanValue
    q11EdgeS000G008082P08AtanMagnitude_exact q11EdgeS000G008082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P08AtanArgument = N3.frac (5781702429330222473879) (74648400950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt7 : (0 : Int) * 74648400950000000000 ≤ (5781702429330222473879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781702429330222473879 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G008082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082P08AtanPositive.lo = N3.frac (62312849585644947941010313075861141979785246945975777928917338622942371110510474000046886324669605854661393554726742669884394683887868971284577363944568866396290879264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fbbddac293a1c672
  have hBridge10 : q11EdgeS000G008082P08AtanPositive.hi = N3.frac (62312849585681326219361301604649688172370731416008433491454714265242849966578535884510486988414272684952328505485127149151953823124396248760960874944845482703137916381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9bcef28a18f79343
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1712913660371 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62312849585644947941010313075861141979785246945975777928917338622942371110510474000046886324669605854661393554726742669884394683887868971284577363944568866396290879264719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32451822193027841690571247027325643353022895579588829101991721694575211325603789131156957108872005860410536228894917888340651749307389739463726701328051749133473697234944 rfl
  have hInt13 : (62312849585644947941010313075861141979785246945975777928917338622942371110510474000046886324669605854661393554726742669884394683887868971284577363944568866396290879264719 : Int) * 1099511627776 < ((1712913660371 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7546517632460903571674881958568237889272742702748913259736484597712751689546103806320500928459904067666094274177440889494144073476195202508708065724748250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G008082P08AtanPositive.lo) = N3.frac (1712913660371) 1099511627776 := root129_rdn_cert (1712913660371 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1712913660373 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62312849585681326219361301604649688172370731416008433491454714265242849966578535884510486988414272684952328505485127149151953823124396248760960874944845482703137916381233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32451822412922914775322979555664973785901066738661944045236543741952385942529506609612153283520327297615630205350632522805392662007860375051436316086023023354471207927807 rfl
  have hInt17 : (62312849585681326219361301604649688172370731416008433491454714265242849966578535884510486988414272684952328505485127149151953823124396248760960874944845482703137916381233 : Int) * 1099511627776 ≤ (1712913660373 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7546517412565830486923149430228907456394571543675798316491662550335577072620386327865304753811582630461000297721726255029403160775724566920998450966776976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G008082P08AtanPositive.hi) = N3.frac (1712913660373) 1099511627776 := root129_rup_cert (1712913660373 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G008082P08AtanValue.lo = N3.frac (1712913660371) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G008082P08AtanValue.hi = N3.frac (1712913660373) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712913660371 : Int) * 1099511627776 = (1712913660371 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G008082P08AtanPositive.lo) = q11EdgeS000G008082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712913660373 : Int) * 1099511627776 = (1712913660373 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G008082P08AtanPositive.hi) = q11EdgeS000G008082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G008082P08 : EV := ⟨⟨((-530527105037 : Rat) / 549755813888), ((-265263552023 : Rat) / 274877906944)⟩, ⟨((319520504293 : Rat) / 2199023255552), ((159760253859 : Rat) / 1099511627776)⟩, ⟨((1712913660371 : Rat) / 1099511627776), ((1712913660373 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G008082P08AtU_exact : edge q11EdgeS000G008082P08U q11EdgeS000G008082Y = q11EdgeS000G008082P08 := by
  refine q11Edge082_exact q11EdgeS000G008082P08U q11EdgeS000G008082Y q11EdgeS000G008082P08LogArgument q11EdgeS000G008082P08AtanArgument q11EdgeS000G008082P08LogValue q11EdgeS000G008082P08AtanValue q11EdgeS000G008082P08
    q11EdgeS000G008082P08LogArgument_exact q11EdgeS000G008082P08AtanArgument_exact q11EdgeS000G008082P08LogValue_exact q11EdgeS000G008082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P08U = N3.frac (5781702429330222473879) (5000212520118395605000) := rfl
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
  have hInt18 : (0 : Int) * 5000212520118395605000 ≤ (5781702429330222473879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781702429330222473879 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G008082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000042504023679121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000042504023679120 rfl
  have hInt22 : (0 : Int) * 1000042504023679121 ≤ (14929680190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14929680190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G008082P08LogValue.lo = N3.frac (319520504293) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G008082P08LogValue.hi = N3.frac (159760253859) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (319520504293 : Int) * (2199023255552 : Int) = (319520504293 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P08LogValue.lo) = N3.frac (319520504293) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (159760253859 : Int) * (1099511627776 : Int) = (159760253859 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P08LogValue.hi) = N3.frac (159760253859) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G008082P08AtanValue.lo = N3.frac (1712913660371) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G008082P08AtanValue.hi = N3.frac (1712913660373) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((319520504293 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879502751259 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1879502751259) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995583614442624599790148648960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5781702429330222473879 : Int) * (-1879502751259 : Int) * (10995583614442624599790148648960000 : Int) = (-10866725622886997156294133761863661 : Int) * 5000212520118395605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10866725622886997156294133761863661) (10995583614442624599790148648960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14929680190000000 : Int) * (1712913660371 : Int) * (8590299698783300468586053632 : Int) = (199791040175166458988203125 : Int) * 1000042504023679121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G008082Y * q11EdgeS000G008082P08AtanValue.lo) = N3.frac (199791040175166458988203125) (8590299698783300468586053632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995583614442624599790148648960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995583614442624599790148648960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10866725622886997156294133761863661 : Int) * 8590299698783300468586053632 + (199791040175166458988203125 : Int) * 10995583614442624599790148648960000) * (10995583614442624599790148648960000 : Int) = (-10610993091462784088789233761863661 : Int) * 10995583614442624599790148648960000 * 8590299698783300468586053632 := rfl
  have hBridge57 : ((q11EdgeS000G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P08AtanValue.lo)) = N3.frac (-10610993091462784088789233761863661) (10995583614442624599790148648960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((159760253859 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-939751373917 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P08LogValue.hi) - (1 : Rat)) = N3.frac (-939751373917) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5781702429330222473879 : Int) * (-939751373917 : Int) * (5497791807221312299895074324480000 : Int) = (-5433362801542333167919060894414043 : Int) * 5000212520118395605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P08LogValue.hi) - (1 : Rat))) = N3.frac (-5433362801542333167919060894414043) (5497791807221312299895074324480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14929680190000000 : Int) * (1712913660373 : Int) * (8590299698783300468586053632 : Int) = (199791040175399735241171875 : Int) * 1000042504023679121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G008082Y * q11EdgeS000G008082P08AtanValue.hi) = N3.frac (199791040175399735241171875) (8590299698783300468586053632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590299698783300468586053632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5433362801542333167919060894414043 : Int) * 8590299698783300468586053632 + (199791040175399735241171875 : Int) * 5497791807221312299895074324480000) * (5497791807221312299895074324480000 : Int) = (-5305496535830077337364710894414043 : Int) * 5497791807221312299895074324480000 * 8590299698783300468586053632 := rfl
  have hBridge77 : ((q11EdgeS000G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P08AtanValue.hi)) = N3.frac (-5305496535830077337364710894414043) (5497791807221312299895074324480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995583614442624599790148648960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1061054210074 : Int) * 10995583614442624599790148648960000 ≤ (-10610993091462784088789233761863661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10900640136173234398801264130392064 rfl
  have hInt80 : (-10610993091462784088789233761863661 : Int) * 1099511627776 < ((-1061054210074 : Int)+1) * 10995583614442624599790148648960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94943478269390200988884518567935 rfl
  have hBridge81 : (rdn ((q11EdgeS000G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P08AtanValue.lo))) = N3.frac (-1061054210074) 1099511627776 := root129_rdn_cert (-1061054210074 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5497791807221312299895074324480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1061054208092 : Int)-1) * 5497791807221312299895074324480000 < (-5305496535830077337364710894414043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 935400611567432655678039373381631 rfl
  have hInt84 : (-5305496535830077337364710894414043 : Int) * 1099511627776 ≤ (-1061054208092 : Int) * 5497791807221312299895074324480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4562391195653879644217034951098368 rfl
  have hBridge85 : (rup ((q11EdgeS000G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P08AtanValue.hi))) = N3.frac (-1061054208092) 1099511627776 := root129_rup_cert (-1061054208092 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G008082P08.g.lo = N3.frac (-530527105037) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1061054210074 : Int) * 549755813888 = (-530527105037 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P08AtanValue.lo))) = q11EdgeS000G008082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G008082P08.g.hi = N3.frac (-265263552023) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1061054208092 : Int) * 274877906944 = (-265263552023 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P08AtanValue.hi))) = q11EdgeS000G008082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G008082P08.l.lo = N3.frac (319520504293) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (319520504293 : Int) * 2199023255552 = (319520504293 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P08LogValue.lo) = q11EdgeS000G008082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G008082P08.l.hi = N3.frac (159760253859) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (159760253859 : Int) * 1099511627776 = (159760253859 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P08LogValue.hi) = q11EdgeS000G008082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G008082P08.a.lo = N3.frac (1712913660371) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1712913660371 : Int) * 1099511627776 = (1712913660371 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G008082P08AtanValue.lo = q11EdgeS000G008082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G008082P08.a.hi = N3.frac (1712913660373) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1712913660373 : Int) * 1099511627776 = (1712913660373 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G008082P08AtanValue.hi = q11EdgeS000G008082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G008082P08_exact : edge (q11EdgeS000G008082X - pinnedEdge 8) q11EdgeS000G008082Y = q11EdgeS000G008082P08 := by
  rw [q11EdgeS000G008082P08U_exact]
  exact q11EdgeS000G008082P08AtU_exact

end Li2Lean.P0.Q11Data
end
