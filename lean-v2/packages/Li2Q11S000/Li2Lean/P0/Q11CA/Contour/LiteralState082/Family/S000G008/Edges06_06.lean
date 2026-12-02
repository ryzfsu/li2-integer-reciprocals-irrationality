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
def q11EdgeS000G008082P06U : Rat := ((7031755559359821375129 : Rat) / 5000212520118395605000)
def q11EdgeS000G008082P06LogArgument : Rat := ((49451158630352146351652711606221724539766641 : Rat) / 25002125246348756772881966719283316025000000)
def q11EdgeS000G008082P06AtanArgument : Rat := ((7031755559359821375129 : Rat) / 74648400950000000000)
theorem q11EdgeS000G008082P06U_exact : q11EdgeS000G008082X - pinnedEdge 6 = q11EdgeS000G008082P06U := by
  have hBridge1 : q11EdgeS000G008082X = N3.frac (12031968079478216980129) (5000212520118395605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031968079478216980129 : Int) * 32 - (32 : Int) * 5000212520118395605000) * (5000212520118395605000 : Int) = (7031755559359821375129 : Int) * 5000212520118395605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G008082X - pinnedEdge 6) = N3.frac (7031755559359821375129) (5000212520118395605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G008082P06U = N3.frac (7031755559359821375129) (5000212520118395605000) := rfl
  have hInt9 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7031755559359821375129 : Int) * 5000212520118395605000 = (7031755559359821375129 : Int) * 5000212520118395605000 := rfl
  have hBridge12 : (q11EdgeS000G008082X - pinnedEdge 6) = q11EdgeS000G008082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G008082P06LogArgument_exact : q11EdgeS000G008082P06U ^ 2 + q11EdgeS000G008082Y ^ 2 = q11EdgeS000G008082P06LogArgument := by
  have hBridge1 : q11EdgeS000G008082P06U = N3.frac (7031755559359821375129) (5000212520118395605000) := rfl
  have hInt2 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7031755559359821375129 : Int) * (7031755559359821375129 : Int) * (25002125246348756772881966719283316025000000 : Int) = (49445586246587754390750211606221724539766641 : Int) * 5000212520118395605000 * 5000212520118395605000 := rfl
  have hBridge6 : (q11EdgeS000G008082P06U * q11EdgeS000G008082P06U) = N3.frac (49445586246587754390750211606221724539766641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P06U ^ 2) = (q11EdgeS000G008082P06U * q11EdgeS000G008082P06U) := pow_two q11EdgeS000G008082P06U
  have hBridge8 : (q11EdgeS000G008082P06U ^ 2) = N3.frac (49445586246587754390750211606221724539766641) (25002125246348756772881966719283316025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49445586246587754390750211606221724539766641 : Int) * 1000085009853950270915278668771332641 + (222895350575678436100000000000000 : Int) * 25002125246348756772881966719283316025000000) * (25002125246348756772881966719283316025000000 : Int) = (49451158630352146351652711606221724539766641 : Int) * 25002125246348756772881966719283316025000000 * 1000085009853950270915278668771332641 := rfl
  have hBridge21 : ((q11EdgeS000G008082P06U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = N3.frac (49451158630352146351652711606221724539766641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G008082P06LogArgument = N3.frac (49451158630352146351652711606221724539766641) (25002125246348756772881966719283316025000000) := rfl
  have hInt23 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49451158630352146351652711606221724539766641 : Int) * 25002125246348756772881966719283316025000000 = (49451158630352146351652711606221724539766641 : Int) * 25002125246348756772881966719283316025000000 := rfl
  have hBridge26 : ((q11EdgeS000G008082P06U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = q11EdgeS000G008082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G008082P06AtanArgument_exact : q11EdgeS000G008082P06U / q11EdgeS000G008082Y = q11EdgeS000G008082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G008082P06U = N3.frac (7031755559359821375129) (5000212520118395605000) := rfl
  have hBridge2 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14929680190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7031755559359821375129 : Int) * 1000042504023679121 * (74648400950000000000 : Int) = (7031755559359821375129 : Int) * 5000212520118395605000 * (14929680190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G008082P06U / q11EdgeS000G008082Y) = N3.frac (7031755559359821375129) (74648400950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G008082P06AtanArgument = N3.frac (7031755559359821375129) (74648400950000000000) := rfl
  have hInt10 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7031755559359821375129 : Int) * 74648400950000000000 = (7031755559359821375129 : Int) * 74648400950000000000 := rfl
  have hBridge13 : (q11EdgeS000G008082P06U / q11EdgeS000G008082Y) = q11EdgeS000G008082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G008082P06LogK : Int := 1
def q11EdgeS000G008082P06LogDown : Rat := ((1087350042953 : Rat) / 1099511627776)
def q11EdgeS000G008082P06LogUp : Rat := ((543675021477 : Rat) / 549755813888)
def q11EdgeS000G008082P06LogY : Rat := ((-12161584823 : Rat) / 2186861670729)
theorem q11EdgeS000G008082P06LogK_exact : logRed q11EdgeS000G008082P06LogArgument = q11EdgeS000G008082P06LogK := by
  have hBridge1 : q11EdgeS000G008082P06LogArgument = N3.frac (49451158630352146351652711606221724539766641) (25002125246348756772881966719283316025000000) := rfl
  have hInt2 : (25002125246348756772881966719283316025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (863197380329172349028364652744089650938961 : Int) * 49451158630352146351652711606221724539766641 + (-1707299286095532227272169530395627461725819 : Int) * 25002125246348756772881966719283316025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G008082P06LogArgument.num = (49451158630352146351652711606221724539766641 : Int) ∧ q11EdgeS000G008082P06LogArgument.den = (25002125246348756772881966719283316025000000 : Nat) := N3.canonical hInt2 (863197380329172349028364652744089650938961) (-1707299286095532227272169530395627461725819) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49451158630352146351652711606221724539766641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49451158630352146351652711606221724539766641 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49451158630352146351652711606221724539766641 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (49451158630352146351652711606221724539766641 : Int) * 1 * (50004250492697513545763933438566632050000000 : Int) = (49451158630352146351652711606221724539766641 : Int) * 25002125246348756772881966719283316025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G008082P06LogArgument / pow2z (1 : Int)) = N3.frac (49451158630352146351652711606221724539766641) (50004250492697513545763933438566632050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50004250492697513545763933438566632050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50004250492697513545763933438566632049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49451158630352146351652711606221724539766641 : Int) * 3 ≤ (4 : Int) * 50004250492697513545763933438566632050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51663526079733615128097598935601354580700077 rfl
  have hBridge42 : (q11EdgeS000G008082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50004250492697513545763933438566632050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50004250492697513545763933438566632049999999 rfl
  have hInt45 : (2 : Int) * 50004250492697513545763933438566632050000000 ≤ (49451158630352146351652711606221724539766641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48344974905661411963430267941531909519299923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G008082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G008082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G008082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49451158630352146351652711606221724539766641 : Int) - (Nat.log2 25002125246348756772881966719283316025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G008082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G008082P06LogDown_exact : rdn (q11EdgeS000G008082P06LogArgument / pow2z q11EdgeS000G008082P06LogK) = q11EdgeS000G008082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G008082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G008082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P06LogArgument = N3.frac (49451158630352146351652711606221724539766641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50004250492697513545763933438566632050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49451158630352146351652711606221724539766641 : Int) * 1 * (50004250492697513545763933438566632050000000 : Int) = (49451158630352146351652711606221724539766641 : Int) * 25002125246348756772881966719283316025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P06LogArgument / pow2z q11EdgeS000G008082P06LogK) = N3.frac (49451158630352146351652711606221724539766641) (50004250492697513545763933438566632050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50004250492697513545763933438566632050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087350042953 : Int) * 50004250492697513545763933438566632050000000 ≤ (49451158630352146351652711606221724539766641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 466348378340290377475531572657445443820416 rfl
  have hInt18 : (49451158630352146351652711606221724539766641 : Int) * 1099511627776 < ((1087350042953 : Int)+1) * 50004250492697513545763933438566632050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49537902114357223168288401865909186606179583 rfl
  have hBridge19 : (rdn (q11EdgeS000G008082P06LogArgument / pow2z q11EdgeS000G008082P06LogK)) = N3.frac (1087350042953) 1099511627776 := root129_rdn_cert (1087350042953 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082P06LogDown = N3.frac (1087350042953) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087350042953 : Int) * 1099511627776 = (1087350042953 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G008082P06LogArgument / pow2z q11EdgeS000G008082P06LogK)) = q11EdgeS000G008082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082P06LogUp_exact : rup (q11EdgeS000G008082P06LogArgument / pow2z q11EdgeS000G008082P06LogK) = q11EdgeS000G008082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G008082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G008082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P06LogArgument = N3.frac (49451158630352146351652711606221724539766641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50004250492697513545763933438566632050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49451158630352146351652711606221724539766641 : Int) * 1 * (50004250492697513545763933438566632050000000 : Int) = (49451158630352146351652711606221724539766641 : Int) * 25002125246348756772881966719283316025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P06LogArgument / pow2z q11EdgeS000G008082P06LogK) = N3.frac (49451158630352146351652711606221724539766641) (50004250492697513545763933438566632050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50004250492697513545763933438566632050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087350042954 : Int)-1) * 50004250492697513545763933438566632050000000 < (49451158630352146351652711606221724539766641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 466348378340290377475531572657445443820415 rfl
  have hInt18 : (49451158630352146351652711606221724539766641 : Int) * 1099511627776 ≤ (1087350042954 : Int) * 50004250492697513545763933438566632050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49537902114357223168288401865909186606179584 rfl
  have hBridge19 : (rup (q11EdgeS000G008082P06LogArgument / pow2z q11EdgeS000G008082P06LogK)) = N3.frac (1087350042954) 1099511627776 := root129_rup_cert (1087350042954 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082P06LogUp = N3.frac (543675021477) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087350042954 : Int) * 549755813888 = (543675021477 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G008082P06LogArgument / pow2z q11EdgeS000G008082P06LogK)) = q11EdgeS000G008082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082P06LogY_exact : logCoordinate q11EdgeS000G008082P06LogDown = q11EdgeS000G008082P06LogY := by
  have hBridge1 : q11EdgeS000G008082P06LogDown = N3.frac (1087350042953) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1087350042953 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12161584823 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G008082P06LogDown - (1 : Rat)) = N3.frac (-12161584823) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1087350042953 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186861670729 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G008082P06LogDown + (1 : Rat)) = N3.frac (2186861670729) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12161584823 : Int) * 1099511627776 * (2186861670729 : Int) = (-12161584823 : Int) * 1099511627776 * (2186861670729 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G008082P06LogDown - (1 : Rat)) / (q11EdgeS000G008082P06LogDown + (1 : Rat))) = N3.frac (-12161584823) (2186861670729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G008082P06LogDown = ((q11EdgeS000G008082P06LogDown - (1 : Rat)) / (q11EdgeS000G008082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G008082P06LogDown = N3.frac (-12161584823) (2186861670729) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G008082P06LogY = N3.frac (-12161584823) (2186861670729) := rfl
  have hInt23 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12161584823 : Int) * 2186861670729 = (-12161584823 : Int) * 2186861670729 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G008082P06LogDown = q11EdgeS000G008082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G008082P06LogH0 : Rat := ((963115415369759593039217072762466563525868431731584861629553895534074049858190982601105258761319894862013091318981952146174412 : Rat) / 963105486532734871407008701342158302052063023502482865531877171619825571485809228991726339104363869185404166776231546442282385)
def q11EdgeS000G008082P06LogH1 : Rat := ((67130214622436901078637689272504635699751143337193622607029356323731749576473212491581649156026002763 : Rat) / 201386906809667730184811317442295558048294140331884997040004139690911963516008368291775206844909793985)
def q11EdgeS000G008082P06LogH2 : Rat := ((8422251300414596999690217315225298178148004131625586768334795522950606122592 : Rat) / 42110326232667888224466244518353485147668278249346016930143582521857691961585)
def q11EdgeS000G008082P06LogH3 : Rat := ((251587107998014410676358710437756723485476074726295 : Rat) / 1761067393619245635951261159647928853090971916349037)
def q11EdgeS000G008082P06LogH4 : Rat := ((5845259419249847620530868 : Rat) / 52606003635939965369305851)
def q11EdgeS000G008082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082P06LogP1 : Rat := ((147904145407023941329 : Rat) / 4782363966903633215391441)
def q11EdgeS000G008082P06LogP2 : Rat := ((21875636228582081239260306224993234286241 : Rat) / 22871005111938255012354041034388686403778856056481)
def q11EdgeS000G008082P06LogP3 : Rat := ((3235497281623364964850275891835200440171380034489907975954289 : Rat) / 109377470734202307076535700047671389993943579868431212805567746810019979121)
def q11EdgeS000G008082P06LogP4 : Rat := ((478543460405252862874742600124770643874965391568571112175381974075332668721910081 : Rat) / 523082874830305792687821603746222228696867896965935057246763999197173931210411346212403134662103361)
def q11EdgeS000G008082P06LogP5 : Rat := ((70778561551358923543655322188669609752587797776685185967710560566461194132084756477209467225757637649 : Rat) / 2501572692292817847810412211278333252083280580525929520862018627583962523339764231147341140530815244637413420198004016733201)
def q11EdgeS000G008082P06LogP6 : Rat := ((10468442659392184259076040319668067946659810876096145372899055845478035886242015059867823232766164287435280209020217495521 : Rat) / 11963431104211282171442170188293976149420130582191188994482606660099921852523855604979856670816228602481614425672991243101903551074429107185275932641)
theorem q11EdgeS000G008082P06LogH6_exact : hsum (q11EdgeS000G008082P06LogY ^ 2) 6 0 = q11EdgeS000G008082P06LogH6 := by
  have hBridge1 : q11EdgeS000G008082P06LogY = N3.frac (-12161584823) (2186861670729) := rfl
  have hInt2 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12161584823 : Int) * (-12161584823 : Int) * (4782363966903633215391441 : Int) = (147904145407023941329 : Int) * 2186861670729 * 2186861670729 := rfl
  have hBridge6 : (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) = N3.frac (147904145407023941329) (4782363966903633215391441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P06LogY ^ 2) = (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) := pow_two q11EdgeS000G008082P06LogY
  have hBridge8 : (q11EdgeS000G008082P06LogY ^ 2) = N3.frac (147904145407023941329) (4782363966903633215391441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G008082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G008082P06LogH5_exact : hsum (q11EdgeS000G008082P06LogY ^ 2) 5 1 = q11EdgeS000G008082P06LogH5 := by
  have hBridge1 : q11EdgeS000G008082P06LogY = N3.frac (-12161584823) (2186861670729) := rfl
  have hInt2 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12161584823 : Int) * (-12161584823 : Int) * (4782363966903633215391441 : Int) = (147904145407023941329 : Int) * 2186861670729 * 2186861670729 := rfl
  have hBridge6 : (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) = N3.frac (147904145407023941329) (4782363966903633215391441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P06LogY ^ 2) = (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) := pow_two q11EdgeS000G008082P06LogY
  have hBridge8 : (q11EdgeS000G008082P06LogY ^ 2) = N3.frac (147904145407023941329) (4782363966903633215391441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147904145407023941329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4782363966903633215391441 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G008082P06LogY ^ 2) * q11EdgeS000G008082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082P06LogY ^ 2) * q11EdgeS000G008082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082P06LogY ^ 2) * q11EdgeS000G008082P06LogH6)) = q11EdgeS000G008082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P06LogY ^ 2) 5 0 q11EdgeS000G008082P06LogH6 q11EdgeS000G008082P06LogH5 q11EdgeS000G008082P06LogH6_exact hBridge32
theorem q11EdgeS000G008082P06LogH4_exact : hsum (q11EdgeS000G008082P06LogY ^ 2) 4 2 = q11EdgeS000G008082P06LogH4 := by
  have hBridge1 : q11EdgeS000G008082P06LogY = N3.frac (-12161584823) (2186861670729) := rfl
  have hInt2 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12161584823 : Int) * (-12161584823 : Int) * (4782363966903633215391441 : Int) = (147904145407023941329 : Int) * 2186861670729 * 2186861670729 := rfl
  have hBridge6 : (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) = N3.frac (147904145407023941329) (4782363966903633215391441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P06LogY ^ 2) = (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) := pow_two q11EdgeS000G008082P06LogY
  have hBridge8 : (q11EdgeS000G008082P06LogY ^ 2) = N3.frac (147904145407023941329) (4782363966903633215391441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P06LogH4 = N3.frac (5845259419249847620530868) (52606003635939965369305851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52606003635939965369305851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147904145407023941329 : Int) * (1 : Int) * (52606003635939965369305851 : Int) = (147904145407023941329 : Int) * 4782363966903633215391441 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G008082P06LogY ^ 2) * q11EdgeS000G008082P06LogH5) = N3.frac (147904145407023941329) (52606003635939965369305851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52606003635939965369305851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52606003635939965369305851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52606003635939965369305851 + (147904145407023941329 : Int) * 9) * (52606003635939965369305851 : Int) = (5845259419249847620530868 : Int) * 9 * 52606003635939965369305851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082P06LogY ^ 2) * q11EdgeS000G008082P06LogH5)) = N3.frac (5845259419249847620530868) (52606003635939965369305851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52606003635939965369305851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52606003635939965369305851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5845259419249847620530868 : Int) * 52606003635939965369305851 = (5845259419249847620530868 : Int) * 52606003635939965369305851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082P06LogY ^ 2) * q11EdgeS000G008082P06LogH5)) = q11EdgeS000G008082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P06LogY ^ 2) 4 1 q11EdgeS000G008082P06LogH5 q11EdgeS000G008082P06LogH4 q11EdgeS000G008082P06LogH5_exact hBridge32
theorem q11EdgeS000G008082P06LogH3_exact : hsum (q11EdgeS000G008082P06LogY ^ 2) 3 3 = q11EdgeS000G008082P06LogH3 := by
  have hBridge1 : q11EdgeS000G008082P06LogY = N3.frac (-12161584823) (2186861670729) := rfl
  have hInt2 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12161584823 : Int) * (-12161584823 : Int) * (4782363966903633215391441 : Int) = (147904145407023941329 : Int) * 2186861670729 * 2186861670729 := rfl
  have hBridge6 : (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) = N3.frac (147904145407023941329) (4782363966903633215391441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P06LogY ^ 2) = (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) := pow_two q11EdgeS000G008082P06LogY
  have hBridge8 : (q11EdgeS000G008082P06LogY ^ 2) = N3.frac (147904145407023941329) (4782363966903633215391441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P06LogH3 = N3.frac (251587107998014410676358710437756723485476074726295) (1761067393619245635951261159647928853090971916349037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P06LogH4 = N3.frac (5845259419249847620530868) (52606003635939965369305851) := rfl
  have hInt19 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52606003635939965369305851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (251581056231320805135894451378275550441567416621291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147904145407023941329 : Int) * (5845259419249847620530868 : Int) * (251581056231320805135894451378275550441567416621291 : Int) = (864538099086505780608437068739006272665443572 : Int) * 4782363966903633215391441 * 52606003635939965369305851 := rfl
  have hBridge23 : ((q11EdgeS000G008082P06LogY ^ 2) * q11EdgeS000G008082P06LogH4) = N3.frac (864538099086505780608437068739006272665443572) (251581056231320805135894451378275550441567416621291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (251581056231320805135894451378275550441567416621291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1761067393619245635951261159647928853090971916349037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 251581056231320805135894451378275550441567416621291 + (864538099086505780608437068739006272665443572 : Int) * 7) * (1761067393619245635951261159647928853090971916349037 : Int) = (251587107998014410676358710437756723485476074726295 : Int) * 7 * 251581056231320805135894451378275550441567416621291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082P06LogY ^ 2) * q11EdgeS000G008082P06LogH4)) = N3.frac (251587107998014410676358710437756723485476074726295) (1761067393619245635951261159647928853090971916349037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1761067393619245635951261159647928853090971916349037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1761067393619245635951261159647928853090971916349037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (251587107998014410676358710437756723485476074726295 : Int) * 1761067393619245635951261159647928853090971916349037 = (251587107998014410676358710437756723485476074726295 : Int) * 1761067393619245635951261159647928853090971916349037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082P06LogY ^ 2) * q11EdgeS000G008082P06LogH4)) = q11EdgeS000G008082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P06LogY ^ 2) 3 2 q11EdgeS000G008082P06LogH4 q11EdgeS000G008082P06LogH3 q11EdgeS000G008082P06LogH4_exact hBridge32
theorem q11EdgeS000G008082P06LogH2_exact : hsum (q11EdgeS000G008082P06LogY ^ 2) 2 4 = q11EdgeS000G008082P06LogH2 := by
  have hBridge1 : q11EdgeS000G008082P06LogY = N3.frac (-12161584823) (2186861670729) := rfl
  have hInt2 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12161584823 : Int) * (-12161584823 : Int) * (4782363966903633215391441 : Int) = (147904145407023941329 : Int) * 2186861670729 * 2186861670729 := rfl
  have hBridge6 : (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) = N3.frac (147904145407023941329) (4782363966903633215391441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P06LogY ^ 2) = (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) := pow_two q11EdgeS000G008082P06LogY
  have hBridge8 : (q11EdgeS000G008082P06LogY ^ 2) = N3.frac (147904145407023941329) (4782363966903633215391441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P06LogH2 = N3.frac (8422251300414596999690217315225298178148004131625586768334795522950606122592) (42110326232667888224466244518353485147668278249346016930143582521857691961585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P06LogH3 = N3.frac (251587107998014410676358710437756723485476074726295) (1761067393619245635951261159647928853090971916349037) := rfl
  have hInt19 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1761067393619245635951261159647928853090971916349037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8422065246533577644893248903670697029533655649869203386028716504371538392317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147904145407023941329 : Int) * (251587107998014410676358710437756723485476074726295 : Int) * (8422065246533577644893248903670697029533655649869203386028716504371538392317 : Int) = (37210776203870959393682310920229722869696351276676461215803715813546055 : Int) * 4782363966903633215391441 * 1761067393619245635951261159647928853090971916349037 := rfl
  have hBridge23 : ((q11EdgeS000G008082P06LogY ^ 2) * q11EdgeS000G008082P06LogH3) = N3.frac (37210776203870959393682310920229722869696351276676461215803715813546055) (8422065246533577644893248903670697029533655649869203386028716504371538392317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8422065246533577644893248903670697029533655649869203386028716504371538392317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42110326232667888224466244518353485147668278249346016930143582521857691961585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8422065246533577644893248903670697029533655649869203386028716504371538392317 + (37210776203870959393682310920229722869696351276676461215803715813546055 : Int) * 5) * (42110326232667888224466244518353485147668278249346016930143582521857691961585 : Int) = (8422251300414596999690217315225298178148004131625586768334795522950606122592 : Int) * 5 * 8422065246533577644893248903670697029533655649869203386028716504371538392317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082P06LogY ^ 2) * q11EdgeS000G008082P06LogH3)) = N3.frac (8422251300414596999690217315225298178148004131625586768334795522950606122592) (42110326232667888224466244518353485147668278249346016930143582521857691961585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42110326232667888224466244518353485147668278249346016930143582521857691961585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42110326232667888224466244518353485147668278249346016930143582521857691961585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8422251300414596999690217315225298178148004131625586768334795522950606122592 : Int) * 42110326232667888224466244518353485147668278249346016930143582521857691961585 = (8422251300414596999690217315225298178148004131625586768334795522950606122592 : Int) * 42110326232667888224466244518353485147668278249346016930143582521857691961585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082P06LogY ^ 2) * q11EdgeS000G008082P06LogH3)) = q11EdgeS000G008082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P06LogY ^ 2) 2 3 q11EdgeS000G008082P06LogH3 q11EdgeS000G008082P06LogH2 q11EdgeS000G008082P06LogH3_exact hBridge32
theorem q11EdgeS000G008082P06LogH1_exact : hsum (q11EdgeS000G008082P06LogY ^ 2) 1 5 = q11EdgeS000G008082P06LogH1 := by
  have hBridge1 : q11EdgeS000G008082P06LogY = N3.frac (-12161584823) (2186861670729) := rfl
  have hInt2 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12161584823 : Int) * (-12161584823 : Int) * (4782363966903633215391441 : Int) = (147904145407023941329 : Int) * 2186861670729 * 2186861670729 := rfl
  have hBridge6 : (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) = N3.frac (147904145407023941329) (4782363966903633215391441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P06LogY ^ 2) = (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) := pow_two q11EdgeS000G008082P06LogY
  have hBridge8 : (q11EdgeS000G008082P06LogY ^ 2) = N3.frac (147904145407023941329) (4782363966903633215391441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P06LogH1 = N3.frac (67130214622436901078637689272504635699751143337193622607029356323731749576473212491581649156026002763) (201386906809667730184811317442295558048294140331884997040004139690911963516008368291775206844909793985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P06LogH2 = N3.frac (8422251300414596999690217315225298178148004131625586768334795522950606122592) (42110326232667888224466244518353485147668278249346016930143582521857691961585) := rfl
  have hInt19 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42110326232667888224466244518353485147668278249346016930143582521857691961585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (201386906809667730184811317442295558048294140331884997040004139690911963516008368291775206844909793985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147904145407023941329 : Int) * (8422251300414596999690217315225298178148004131625586768334795522950606122592 : Int) * (201386906809667730184811317442295558048294140331884997040004139690911963516008368291775206844909793985 : Int) = (1245685880991017033916791739449683653096559898623593694643093427761737803756394323246874389404768 : Int) * 4782363966903633215391441 * 42110326232667888224466244518353485147668278249346016930143582521857691961585 := rfl
  have hBridge23 : ((q11EdgeS000G008082P06LogY ^ 2) * q11EdgeS000G008082P06LogH2) = N3.frac (1245685880991017033916791739449683653096559898623593694643093427761737803756394323246874389404768) (201386906809667730184811317442295558048294140331884997040004139690911963516008368291775206844909793985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (201386906809667730184811317442295558048294140331884997040004139690911963516008368291775206844909793985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (201386906809667730184811317442295558048294140331884997040004139690911963516008368291775206844909793985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 201386906809667730184811317442295558048294140331884997040004139690911963516008368291775206844909793985 + (1245685880991017033916791739449683653096559898623593694643093427761737803756394323246874389404768 : Int) * 3) * (201386906809667730184811317442295558048294140331884997040004139690911963516008368291775206844909793985 : Int) = (67130214622436901078637689272504635699751143337193622607029356323731749576473212491581649156026002763 : Int) * 3 * 201386906809667730184811317442295558048294140331884997040004139690911963516008368291775206844909793985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082P06LogY ^ 2) * q11EdgeS000G008082P06LogH2)) = N3.frac (67130214622436901078637689272504635699751143337193622607029356323731749576473212491581649156026002763) (201386906809667730184811317442295558048294140331884997040004139690911963516008368291775206844909793985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (201386906809667730184811317442295558048294140331884997040004139690911963516008368291775206844909793985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (201386906809667730184811317442295558048294140331884997040004139690911963516008368291775206844909793985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67130214622436901078637689272504635699751143337193622607029356323731749576473212491581649156026002763 : Int) * 201386906809667730184811317442295558048294140331884997040004139690911963516008368291775206844909793985 = (67130214622436901078637689272504635699751143337193622607029356323731749576473212491581649156026002763 : Int) * 201386906809667730184811317442295558048294140331884997040004139690911963516008368291775206844909793985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082P06LogY ^ 2) * q11EdgeS000G008082P06LogH2)) = q11EdgeS000G008082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P06LogY ^ 2) 1 4 q11EdgeS000G008082P06LogH2 q11EdgeS000G008082P06LogH1 q11EdgeS000G008082P06LogH2_exact hBridge32
theorem q11EdgeS000G008082P06LogH0_exact : hsum (q11EdgeS000G008082P06LogY ^ 2) 0 6 = q11EdgeS000G008082P06LogH0 := by
  have hBridge1 : q11EdgeS000G008082P06LogY = N3.frac (-12161584823) (2186861670729) := rfl
  have hInt2 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12161584823 : Int) * (-12161584823 : Int) * (4782363966903633215391441 : Int) = (147904145407023941329 : Int) * 2186861670729 * 2186861670729 := rfl
  have hBridge6 : (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) = N3.frac (147904145407023941329) (4782363966903633215391441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P06LogY ^ 2) = (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) := pow_two q11EdgeS000G008082P06LogY
  have hBridge8 : (q11EdgeS000G008082P06LogY ^ 2) = N3.frac (147904145407023941329) (4782363966903633215391441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P06LogH0 = N3.frac (963115415369759593039217072762466563525868431731584861629553895534074049858190982601105258761319894862013091318981952146174412) (963105486532734871407008701342158302052063023502482865531877171619825571485809228991726339104363869185404166776231546442282385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P06LogH1 = N3.frac (67130214622436901078637689272504635699751143337193622607029356323731749576473212491581649156026002763) (201386906809667730184811317442295558048294140331884997040004139690911963516008368291775206844909793985) := rfl
  have hInt19 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (201386906809667730184811317442295558048294140331884997040004139690911963516008368291775206844909793985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (963105486532734871407008701342158302052063023502482865531877171619825571485809228991726339104363869185404166776231546442282385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147904145407023941329 : Int) * (67130214622436901078637689272504635699751143337193622607029356323731749576473212491581649156026002763 : Int) * (963105486532734871407008701342158302052063023502482865531877171619825571485809228991726339104363869185404166776231546442282385 : Int) = (9928837024721632208371420308261473805408229101996097676723914248478372381753609378919656956025676608924542750405703892027 : Int) * 4782363966903633215391441 * 201386906809667730184811317442295558048294140331884997040004139690911963516008368291775206844909793985 := rfl
  have hBridge23 : ((q11EdgeS000G008082P06LogY ^ 2) * q11EdgeS000G008082P06LogH1) = N3.frac (9928837024721632208371420308261473805408229101996097676723914248478372381753609378919656956025676608924542750405703892027) (963105486532734871407008701342158302052063023502482865531877171619825571485809228991726339104363869185404166776231546442282385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (963105486532734871407008701342158302052063023502482865531877171619825571485809228991726339104363869185404166776231546442282385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (963105486532734871407008701342158302052063023502482865531877171619825571485809228991726339104363869185404166776231546442282385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 963105486532734871407008701342158302052063023502482865531877171619825571485809228991726339104363869185404166776231546442282385 + (9928837024721632208371420308261473805408229101996097676723914248478372381753609378919656956025676608924542750405703892027 : Int) * 1) * (963105486532734871407008701342158302052063023502482865531877171619825571485809228991726339104363869185404166776231546442282385 : Int) = (963115415369759593039217072762466563525868431731584861629553895534074049858190982601105258761319894862013091318981952146174412 : Int) * 1 * 963105486532734871407008701342158302052063023502482865531877171619825571485809228991726339104363869185404166776231546442282385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082P06LogY ^ 2) * q11EdgeS000G008082P06LogH1)) = N3.frac (963115415369759593039217072762466563525868431731584861629553895534074049858190982601105258761319894862013091318981952146174412) (963105486532734871407008701342158302052063023502482865531877171619825571485809228991726339104363869185404166776231546442282385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (963105486532734871407008701342158302052063023502482865531877171619825571485809228991726339104363869185404166776231546442282385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (963105486532734871407008701342158302052063023502482865531877171619825571485809228991726339104363869185404166776231546442282385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (963115415369759593039217072762466563525868431731584861629553895534074049858190982601105258761319894862013091318981952146174412 : Int) * 963105486532734871407008701342158302052063023502482865531877171619825571485809228991726339104363869185404166776231546442282385 = (963115415369759593039217072762466563525868431731584861629553895534074049858190982601105258761319894862013091318981952146174412 : Int) * 963105486532734871407008701342158302052063023502482865531877171619825571485809228991726339104363869185404166776231546442282385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082P06LogY ^ 2) * q11EdgeS000G008082P06LogH1)) = q11EdgeS000G008082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P06LogY ^ 2) 0 5 q11EdgeS000G008082P06LogH1 q11EdgeS000G008082P06LogH0 q11EdgeS000G008082P06LogH1_exact hBridge32
theorem q11EdgeS000G008082P06LogP0_exact : (q11EdgeS000G008082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G008082P06LogP0 := by
  have hBridge1 : q11EdgeS000G008082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G008082P06LogP1_exact : (q11EdgeS000G008082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G008082P06LogP1 := by
  have hBridge1 : q11EdgeS000G008082P06LogP1 = N3.frac (147904145407023941329) (4782363966903633215391441) := rfl
  have hBridge2 : q11EdgeS000G008082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082P06LogY = N3.frac (-12161584823) (2186861670729) := rfl
  have hInt4 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12161584823 : Int) * (-12161584823 : Int) * (4782363966903633215391441 : Int) = (147904145407023941329 : Int) * 2186861670729 * 2186861670729 := rfl
  have hBridge8 : (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) = N3.frac (147904145407023941329) (4782363966903633215391441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P06LogY ^ 2) = (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) := pow_two q11EdgeS000G008082P06LogY
  have hBridge10 : (q11EdgeS000G008082P06LogY ^ 2) = N3.frac (147904145407023941329) (4782363966903633215391441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (147904145407023941329 : Int) * (4782363966903633215391441 : Int) = (147904145407023941329 : Int) * 1 * 4782363966903633215391441 := rfl
  have hBridge15 : (q11EdgeS000G008082P06LogP0 * (q11EdgeS000G008082P06LogY ^ 2)) = N3.frac (147904145407023941329) (4782363966903633215391441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (147904145407023941329 : Int) * 4782363966903633215391441 = (147904145407023941329 : Int) * 4782363966903633215391441 := rfl
  have hBridge19 : (q11EdgeS000G008082P06LogP0 * (q11EdgeS000G008082P06LogY ^ 2)) = q11EdgeS000G008082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P06LogY ^ 2) 0 q11EdgeS000G008082P06LogP0 q11EdgeS000G008082P06LogP1 q11EdgeS000G008082P06LogP0_exact hBridge19
theorem q11EdgeS000G008082P06LogP2_exact : (q11EdgeS000G008082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G008082P06LogP2 := by
  have hBridge1 : q11EdgeS000G008082P06LogP2 = N3.frac (21875636228582081239260306224993234286241) (22871005111938255012354041034388686403778856056481) := rfl
  have hBridge2 : q11EdgeS000G008082P06LogP1 = N3.frac (147904145407023941329) (4782363966903633215391441) := rfl
  have hBridge3 : q11EdgeS000G008082P06LogY = N3.frac (-12161584823) (2186861670729) := rfl
  have hInt4 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12161584823 : Int) * (-12161584823 : Int) * (4782363966903633215391441 : Int) = (147904145407023941329 : Int) * 2186861670729 * 2186861670729 := rfl
  have hBridge8 : (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) = N3.frac (147904145407023941329) (4782363966903633215391441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P06LogY ^ 2) = (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) := pow_two q11EdgeS000G008082P06LogY
  have hBridge10 : (q11EdgeS000G008082P06LogY ^ 2) = N3.frac (147904145407023941329) (4782363966903633215391441) := hBridge9.trans hBridge8
  have hInt11 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22871005111938255012354041034388686403778856056481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147904145407023941329 : Int) * (147904145407023941329 : Int) * (22871005111938255012354041034388686403778856056481 : Int) = (21875636228582081239260306224993234286241 : Int) * 4782363966903633215391441 * 4782363966903633215391441 := rfl
  have hBridge15 : (q11EdgeS000G008082P06LogP1 * (q11EdgeS000G008082P06LogY ^ 2)) = N3.frac (21875636228582081239260306224993234286241) (22871005111938255012354041034388686403778856056481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22871005111938255012354041034388686403778856056481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22871005111938255012354041034388686403778856056481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21875636228582081239260306224993234286241 : Int) * 22871005111938255012354041034388686403778856056481 = (21875636228582081239260306224993234286241 : Int) * 22871005111938255012354041034388686403778856056481 := rfl
  have hBridge19 : (q11EdgeS000G008082P06LogP1 * (q11EdgeS000G008082P06LogY ^ 2)) = q11EdgeS000G008082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P06LogY ^ 2) 1 q11EdgeS000G008082P06LogP1 q11EdgeS000G008082P06LogP2 q11EdgeS000G008082P06LogP1_exact hBridge19
theorem q11EdgeS000G008082P06LogP3_exact : (q11EdgeS000G008082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G008082P06LogP3 := by
  have hBridge1 : q11EdgeS000G008082P06LogP3 = N3.frac (3235497281623364964850275891835200440171380034489907975954289) (109377470734202307076535700047671389993943579868431212805567746810019979121) := rfl
  have hBridge2 : q11EdgeS000G008082P06LogP2 = N3.frac (21875636228582081239260306224993234286241) (22871005111938255012354041034388686403778856056481) := rfl
  have hBridge3 : q11EdgeS000G008082P06LogY = N3.frac (-12161584823) (2186861670729) := rfl
  have hInt4 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12161584823 : Int) * (-12161584823 : Int) * (4782363966903633215391441 : Int) = (147904145407023941329 : Int) * 2186861670729 * 2186861670729 := rfl
  have hBridge8 : (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) = N3.frac (147904145407023941329) (4782363966903633215391441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P06LogY ^ 2) = (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) := pow_two q11EdgeS000G008082P06LogY
  have hBridge10 : (q11EdgeS000G008082P06LogY ^ 2) = N3.frac (147904145407023941329) (4782363966903633215391441) := hBridge9.trans hBridge8
  have hInt11 : (22871005111938255012354041034388686403778856056481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109377470734202307076535700047671389993943579868431212805567746810019979121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21875636228582081239260306224993234286241 : Int) * (147904145407023941329 : Int) * (109377470734202307076535700047671389993943579868431212805567746810019979121 : Int) = (3235497281623364964850275891835200440171380034489907975954289 : Int) * 22871005111938255012354041034388686403778856056481 * 4782363966903633215391441 := rfl
  have hBridge15 : (q11EdgeS000G008082P06LogP2 * (q11EdgeS000G008082P06LogY ^ 2)) = N3.frac (3235497281623364964850275891835200440171380034489907975954289) (109377470734202307076535700047671389993943579868431212805567746810019979121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109377470734202307076535700047671389993943579868431212805567746810019979121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109377470734202307076535700047671389993943579868431212805567746810019979121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3235497281623364964850275891835200440171380034489907975954289 : Int) * 109377470734202307076535700047671389993943579868431212805567746810019979121 = (3235497281623364964850275891835200440171380034489907975954289 : Int) * 109377470734202307076535700047671389993943579868431212805567746810019979121 := rfl
  have hBridge19 : (q11EdgeS000G008082P06LogP2 * (q11EdgeS000G008082P06LogY ^ 2)) = q11EdgeS000G008082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P06LogY ^ 2) 2 q11EdgeS000G008082P06LogP2 q11EdgeS000G008082P06LogP3 q11EdgeS000G008082P06LogP2_exact hBridge19
theorem q11EdgeS000G008082P06LogP4_exact : (q11EdgeS000G008082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G008082P06LogP4 := by
  have hBridge1 : q11EdgeS000G008082P06LogP4 = N3.frac (478543460405252862874742600124770643874965391568571112175381974075332668721910081) (523082874830305792687821603746222228696867896965935057246763999197173931210411346212403134662103361) := rfl
  have hBridge2 : q11EdgeS000G008082P06LogP3 = N3.frac (3235497281623364964850275891835200440171380034489907975954289) (109377470734202307076535700047671389993943579868431212805567746810019979121) := rfl
  have hBridge3 : q11EdgeS000G008082P06LogY = N3.frac (-12161584823) (2186861670729) := rfl
  have hInt4 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12161584823 : Int) * (-12161584823 : Int) * (4782363966903633215391441 : Int) = (147904145407023941329 : Int) * 2186861670729 * 2186861670729 := rfl
  have hBridge8 : (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) = N3.frac (147904145407023941329) (4782363966903633215391441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P06LogY ^ 2) = (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) := pow_two q11EdgeS000G008082P06LogY
  have hBridge10 : (q11EdgeS000G008082P06LogY ^ 2) = N3.frac (147904145407023941329) (4782363966903633215391441) := hBridge9.trans hBridge8
  have hInt11 : (109377470734202307076535700047671389993943579868431212805567746810019979121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (523082874830305792687821603746222228696867896965935057246763999197173931210411346212403134662103361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3235497281623364964850275891835200440171380034489907975954289 : Int) * (147904145407023941329 : Int) * (523082874830305792687821603746222228696867896965935057246763999197173931210411346212403134662103361 : Int) = (478543460405252862874742600124770643874965391568571112175381974075332668721910081 : Int) * 109377470734202307076535700047671389993943579868431212805567746810019979121 * 4782363966903633215391441 := rfl
  have hBridge15 : (q11EdgeS000G008082P06LogP3 * (q11EdgeS000G008082P06LogY ^ 2)) = N3.frac (478543460405252862874742600124770643874965391568571112175381974075332668721910081) (523082874830305792687821603746222228696867896965935057246763999197173931210411346212403134662103361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (523082874830305792687821603746222228696867896965935057246763999197173931210411346212403134662103361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (523082874830305792687821603746222228696867896965935057246763999197173931210411346212403134662103361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (478543460405252862874742600124770643874965391568571112175381974075332668721910081 : Int) * 523082874830305792687821603746222228696867896965935057246763999197173931210411346212403134662103361 = (478543460405252862874742600124770643874965391568571112175381974075332668721910081 : Int) * 523082874830305792687821603746222228696867896965935057246763999197173931210411346212403134662103361 := rfl
  have hBridge19 : (q11EdgeS000G008082P06LogP3 * (q11EdgeS000G008082P06LogY ^ 2)) = q11EdgeS000G008082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P06LogY ^ 2) 3 q11EdgeS000G008082P06LogP3 q11EdgeS000G008082P06LogP4 q11EdgeS000G008082P06LogP3_exact hBridge19
theorem q11EdgeS000G008082P06LogP5_exact : (q11EdgeS000G008082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G008082P06LogP5 := by
  have hBridge1 : q11EdgeS000G008082P06LogP5 = N3.frac (70778561551358923543655322188669609752587797776685185967710560566461194132084756477209467225757637649) (2501572692292817847810412211278333252083280580525929520862018627583962523339764231147341140530815244637413420198004016733201) := rfl
  have hBridge2 : q11EdgeS000G008082P06LogP4 = N3.frac (478543460405252862874742600124770643874965391568571112175381974075332668721910081) (523082874830305792687821603746222228696867896965935057246763999197173931210411346212403134662103361) := rfl
  have hBridge3 : q11EdgeS000G008082P06LogY = N3.frac (-12161584823) (2186861670729) := rfl
  have hInt4 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12161584823 : Int) * (-12161584823 : Int) * (4782363966903633215391441 : Int) = (147904145407023941329 : Int) * 2186861670729 * 2186861670729 := rfl
  have hBridge8 : (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) = N3.frac (147904145407023941329) (4782363966903633215391441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P06LogY ^ 2) = (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) := pow_two q11EdgeS000G008082P06LogY
  have hBridge10 : (q11EdgeS000G008082P06LogY ^ 2) = N3.frac (147904145407023941329) (4782363966903633215391441) := hBridge9.trans hBridge8
  have hInt11 : (523082874830305792687821603746222228696867896965935057246763999197173931210411346212403134662103361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2501572692292817847810412211278333252083280580525929520862018627583962523339764231147341140530815244637413420198004016733201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (478543460405252862874742600124770643874965391568571112175381974075332668721910081 : Int) * (147904145407023941329 : Int) * (2501572692292817847810412211278333252083280580525929520862018627583962523339764231147341140530815244637413420198004016733201 : Int) = (70778561551358923543655322188669609752587797776685185967710560566461194132084756477209467225757637649 : Int) * 523082874830305792687821603746222228696867896965935057246763999197173931210411346212403134662103361 * 4782363966903633215391441 := rfl
  have hBridge15 : (q11EdgeS000G008082P06LogP4 * (q11EdgeS000G008082P06LogY ^ 2)) = N3.frac (70778561551358923543655322188669609752587797776685185967710560566461194132084756477209467225757637649) (2501572692292817847810412211278333252083280580525929520862018627583962523339764231147341140530815244637413420198004016733201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2501572692292817847810412211278333252083280580525929520862018627583962523339764231147341140530815244637413420198004016733201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2501572692292817847810412211278333252083280580525929520862018627583962523339764231147341140530815244637413420198004016733201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70778561551358923543655322188669609752587797776685185967710560566461194132084756477209467225757637649 : Int) * 2501572692292817847810412211278333252083280580525929520862018627583962523339764231147341140530815244637413420198004016733201 = (70778561551358923543655322188669609752587797776685185967710560566461194132084756477209467225757637649 : Int) * 2501572692292817847810412211278333252083280580525929520862018627583962523339764231147341140530815244637413420198004016733201 := rfl
  have hBridge19 : (q11EdgeS000G008082P06LogP4 * (q11EdgeS000G008082P06LogY ^ 2)) = q11EdgeS000G008082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P06LogY ^ 2) 4 q11EdgeS000G008082P06LogP4 q11EdgeS000G008082P06LogP5 q11EdgeS000G008082P06LogP4_exact hBridge19
theorem q11EdgeS000G008082P06LogP6_exact : (q11EdgeS000G008082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G008082P06LogP6 := by
  have hBridge1 : q11EdgeS000G008082P06LogP6 = N3.frac (10468442659392184259076040319668067946659810876096145372899055845478035886242015059867823232766164287435280209020217495521) (11963431104211282171442170188293976149420130582191188994482606660099921852523855604979856670816228602481614425672991243101903551074429107185275932641) := rfl
  have hBridge2 : q11EdgeS000G008082P06LogP5 = N3.frac (70778561551358923543655322188669609752587797776685185967710560566461194132084756477209467225757637649) (2501572692292817847810412211278333252083280580525929520862018627583962523339764231147341140530815244637413420198004016733201) := rfl
  have hBridge3 : q11EdgeS000G008082P06LogY = N3.frac (-12161584823) (2186861670729) := rfl
  have hInt4 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12161584823 : Int) * (-12161584823 : Int) * (4782363966903633215391441 : Int) = (147904145407023941329 : Int) * 2186861670729 * 2186861670729 := rfl
  have hBridge8 : (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) = N3.frac (147904145407023941329) (4782363966903633215391441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P06LogY ^ 2) = (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) := pow_two q11EdgeS000G008082P06LogY
  have hBridge10 : (q11EdgeS000G008082P06LogY ^ 2) = N3.frac (147904145407023941329) (4782363966903633215391441) := hBridge9.trans hBridge8
  have hInt11 : (2501572692292817847810412211278333252083280580525929520862018627583962523339764231147341140530815244637413420198004016733201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11963431104211282171442170188293976149420130582191188994482606660099921852523855604979856670816228602481614425672991243101903551074429107185275932641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70778561551358923543655322188669609752587797776685185967710560566461194132084756477209467225757637649 : Int) * (147904145407023941329 : Int) * (11963431104211282171442170188293976149420130582191188994482606660099921852523855604979856670816228602481614425672991243101903551074429107185275932641 : Int) = (10468442659392184259076040319668067946659810876096145372899055845478035886242015059867823232766164287435280209020217495521 : Int) * 2501572692292817847810412211278333252083280580525929520862018627583962523339764231147341140530815244637413420198004016733201 * 4782363966903633215391441 := rfl
  have hBridge15 : (q11EdgeS000G008082P06LogP5 * (q11EdgeS000G008082P06LogY ^ 2)) = N3.frac (10468442659392184259076040319668067946659810876096145372899055845478035886242015059867823232766164287435280209020217495521) (11963431104211282171442170188293976149420130582191188994482606660099921852523855604979856670816228602481614425672991243101903551074429107185275932641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11963431104211282171442170188293976149420130582191188994482606660099921852523855604979856670816228602481614425672991243101903551074429107185275932641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11963431104211282171442170188293976149420130582191188994482606660099921852523855604979856670816228602481614425672991243101903551074429107185275932641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10468442659392184259076040319668067946659810876096145372899055845478035886242015059867823232766164287435280209020217495521 : Int) * 11963431104211282171442170188293976149420130582191188994482606660099921852523855604979856670816228602481614425672991243101903551074429107185275932641 = (10468442659392184259076040319668067946659810876096145372899055845478035886242015059867823232766164287435280209020217495521 : Int) * 11963431104211282171442170188293976149420130582191188994482606660099921852523855604979856670816228602481614425672991243101903551074429107185275932641 := rfl
  have hBridge19 : (q11EdgeS000G008082P06LogP5 * (q11EdgeS000G008082P06LogY ^ 2)) = q11EdgeS000G008082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P06LogY ^ 2) 5 q11EdgeS000G008082P06LogP5 q11EdgeS000G008082P06LogP6 q11EdgeS000G008082P06LogP5_exact hBridge19
def q11EdgeS000G008082P06LogPositive : QI := ⟨((374947020415 : Rat) / 549755813888), ((2929273597 : Rat) / 4294967296)⟩
theorem q11EdgeS000G008082P06LogPositive_exact : logPos q11EdgeS000G008082P06LogArgument q11EdgeS000G008082P06LogK = q11EdgeS000G008082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G008082P06LogArgument q11EdgeS000G008082P06LogK q11EdgeS000G008082P06LogDown q11EdgeS000G008082P06LogUp q11EdgeS000G008082P06LogY q11EdgeS000G008082P06LogH0 q11EdgeS000G008082P06LogP6 q11EdgeS000G008082P06LogPositive
    q11EdgeS000G008082P06LogDown_exact q11EdgeS000G008082P06LogUp_exact q11EdgeS000G008082P06LogY_exact q11EdgeS000G008082P06LogH0_exact q11EdgeS000G008082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P06LogDown = N3.frac (1087350042953) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G008082P06LogUp = N3.frac (543675021477) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G008082P06LogY = N3.frac (-12161584823) (2186861670729) := rfl
  have hBridge7 : q11EdgeS000G008082P06LogH0 = N3.frac (963115415369759593039217072762466563525868431731584861629553895534074049858190982601105258761319894862013091318981952146174412) (963105486532734871407008701342158302052063023502482865531877171619825571485809228991726339104363869185404166776231546442282385) := rfl
  have hBridge8 : q11EdgeS000G008082P06LogP6 = N3.frac (10468442659392184259076040319668067946659810876096145372899055845478035886242015059867823232766164287435280209020217495521) (11963431104211282171442170188293976149420130582191188994482606660099921852523855604979856670816228602481614425672991243101903551074429107185275932641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1087350042953 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1087350042952 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G008082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186861670729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186861670728 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12161584823 : Int) * 1 < (0 : Int) * 2186861670729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12161584822 rfl
  have hBridge16 : q11EdgeS000G008082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G008082P06LogY) = N3.frac (12161584823) (2186861670729) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12161584823) (2186861670729))
  have hInt18 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (963105486532734871407008701342158302052063023502482865531877171619825571485809228991726339104363869185404166776231546442282385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2106178473367242990234730019577352889108372372717842872596736358736146812479013993427414006051723976461535756417387873539325012429106808665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12161584823 : Int) * (963115415369759593039217072762466563525868431731584861629553895534074049858190982601105258761319894862013091318981952146174412 : Int) * (2106178473367242990234730019577352889108372372717842872596736358736146812479013993427414006051723976461535756417387873539325012429106808665 : Int) = (-11713009818358209199864398795910500043021166887241654062930537704187722444113520756237058777977155812801814090612243961031827006490149076 : Int) * 2186861670729 * 963105486532734871407008701342158302052063023502482865531877171619825571485809228991726339104363869185404166776231546442282385 := rfl
  have hBridge22 : (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogH0) = N3.frac (-11713009818358209199864398795910500043021166887241654062930537704187722444113520756237058777977155812801814090612243961031827006490149076) (2106178473367242990234730019577352889108372372717842872596736358736146812479013993427414006051723976461535756417387873539325012429106808665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2106178473367242990234730019577352889108372372717842872596736358736146812479013993427414006051723976461535756417387873539325012429106808665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2106178473367242990234730019577352889108372372717842872596736358736146812479013993427414006051723976461535756417387873539325012429106808665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11713009818358209199864398795910500043021166887241654062930537704187722444113520756237058777977155812801814090612243961031827006490149076 : Int) * (2106178473367242990234730019577352889108372372717842872596736358736146812479013993427414006051723976461535756417387873539325012429106808665 : Int) = (-23426019636716418399728797591821000086042333774483308125861075408375444888227041512474117555954311625603628181224487922063654012980298152 : Int) * 1 * 2106178473367242990234730019577352889108372372717842872596736358736146812479013993427414006051723976461535756417387873539325012429106808665 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogH0)) = N3.frac (-23426019636716418399728797591821000086042333774483308125861075408375444888227041512474117555954311625603628181224487922063654012980298152) (2106178473367242990234730019577352889108372372717842872596736358736146812479013993427414006051723976461535756417387873539325012429106808665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11963431104211282171442170188293976149420130582191188994482606660099921852523855604979856670816228602481614425672991243101903551074429107185275932641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26162368932206769837251275309378121200327384909515971018177230763637057724492655613635000411532133457749740118432425420100815396102844020369060344604170925365289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12161584823 : Int) * (10468442659392184259076040319668067946659810876096145372899055845478035886242015059867823232766164287435280209020217495521 : Int) * (26162368932206769837251275309378121200327384909515971018177230763637057724492655613635000411532133457749740118432425420100815396102844020369060344604170925365289 : Int) = (127312853366909746489998671954611243537830729494781215055850833081395114413970244857025955413655779905997513384772544793687264077783 : Int) * 2186861670729 * 11963431104211282171442170188293976149420130582191188994482606660099921852523855604979856670816228602481614425672991243101903551074429107185275932641 := rfl
  have hBridge32 : ((-q11EdgeS000G008082P06LogY) * q11EdgeS000G008082P06LogP6) = N3.frac (127312853366909746489998671954611243537830729494781215055850833081395114413970244857025955413655779905997513384772544793687264077783) (26162368932206769837251275309378121200327384909515971018177230763637057724492655613635000411532133457749740118432425420100815396102844020369060344604170925365289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186861670729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12161584823 : Int) * (-12161584823 : Int) * (4782363966903633215391441 : Int) = (147904145407023941329 : Int) * 2186861670729 * 2186861670729 := rfl
  have hBridge37 : (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) = N3.frac (147904145407023941329) (4782363966903633215391441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G008082P06LogY ^ 2) = (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogY) := pow_two q11EdgeS000G008082P06LogY
  have hBridge39 : (q11EdgeS000G008082P06LogY ^ 2) = N3.frac (147904145407023941329) (4782363966903633215391441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4782363966903633215391441 - (147904145407023941329 : Int) * 1) * (4782363966903633215391441 : Int) = (4782216062758226191450112 : Int) * 1 * 4782363966903633215391441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G008082P06LogY ^ 2)) = N3.frac (4782216062758226191450112) (4782363966903633215391441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26162368932206769837251275309378121200327384909515971018177230763637057724492655613635000411532133457749740118432425420100815396102844020369060344604170925365289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4782363966903633215391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26161559808759554116708807406539733644712181114368329385252369579173222561073306817759844811935170666034067564348855485754544049331635325015599351404464594485248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4782216062758226191450112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (127312853366909746489998671954611243537830729494781215055850833081395114413970244857025955413655779905997513384772544793687264077783 : Int) * 4782363966903633215391441 * (26161559808759554116708807406539733644712181114368329385252369579173222561073306817759844811935170666034067564348855485754544049331635325015599351404464594485248 : Int) = (127312853366909746489998671954611243537830729494781215055850833081395114413970244857025955413655779905997513384772544793687264077783 : Int) * 26162368932206769837251275309378121200327384909515971018177230763637057724492655613635000411532133457749740118432425420100815396102844020369060344604170925365289 * (4782216062758226191450112 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G008082P06LogY) * q11EdgeS000G008082P06LogP6) / ((1 : Rat) - (q11EdgeS000G008082P06LogY ^ 2))) = N3.frac (127312853366909746489998671954611243537830729494781215055850833081395114413970244857025955413655779905997513384772544793687264077783) (26161559808759554116708807406539733644712181114368329385252369579173222561073306817759844811935170666034067564348855485754544049331635325015599351404464594485248) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26161559808759554116708807406539733644712181114368329385252369579173222561073306817759844811935170666034067564348855485754544049331635325015599351404464594485248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13080779904379777058354403703269866822356090557184164692626184789586611280536653408879922405967585333017033782174427742877272024665817662507799675702232297242624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (127312853366909746489998671954611243537830729494781215055850833081395114413970244857025955413655779905997513384772544793687264077783 : Int) * (13080779904379777058354403703269866822356090557184164692626184789586611280536653408879922405967585333017033782174427742877272024665817662507799675702232297242624 : Int) = (127312853366909746489998671954611243537830729494781215055850833081395114413970244857025955413655779905997513384772544793687264077783 : Int) * 1 * 26161559808759554116708807406539733644712181114368329385252369579173222561073306817759844811935170666034067564348855485754544049331635325015599351404464594485248 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G008082P06LogY) * q11EdgeS000G008082P06LogP6) / ((1 : Rat) - (q11EdgeS000G008082P06LogY ^ 2)))) = N3.frac (127312853366909746489998671954611243537830729494781215055850833081395114413970244857025955413655779905997513384772544793687264077783) (13080779904379777058354403703269866822356090557184164692626184789586611280536653408879922405967585333017033782174427742877272024665817662507799675702232297242624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G008082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G008082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G008082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G008082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((543675021477 : Int) * 1099511627776 - (1087350042953 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G008082P06LogUp - q11EdgeS000G008082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087350042953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1087350042953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1087350042953 : Int) = (1 : Int) * 1099511627776 * (1087350042953 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G008082P06LogUp - q11EdgeS000G008082P06LogDown) / q11EdgeS000G008082P06LogDown) = N3.frac (1) (1087350042953) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2106178473367242990234730019577352889108372372717842872596736358736146812479013993427414006051723976461535756417387873539325012429106808665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13080779904379777058354403703269866822356090557184164692626184789586611280536653408879922405967585333017033782174427742877272024665817662507799675702232297242624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5036100263186214167466445425758898726607094864515903406661081143990845343006611562418770126297520353211558006137154681007749729496339800065502875145359434438410240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-23426019636716418399728797591821000086042333774483308125861075408375444888227041512474117555954311625603628181224487922063654012980298152 : Int) * 13080779904379777058354403703269866822356090557184164692626184789586611280536653408879922405967585333017033782174427742877272024665817662507799675702232297242624 - (127312853366909746489998671954611243537830729494781215055850833081395114413970244857025955413655779905997513384772544793687264077783 : Int) * 2106178473367242990234730019577352889108372372717842872596736358736146812479013993427414006051723976461535756417387873539325012429106808665) * (5036100263186214167466445425758898726607094864515903406661081143990845343006611562418770126297520353211558006137154681007749729496339800065502875145359434438410240 : Int) = (-56014143696597441330139209303347292841345336788149212134372214287953573085530275833222569243383455071336153374445871411593281207941184783849004188032540166842967 : Int) * 2106178473367242990234730019577352889108372372717842872596736358736146812479013993427414006051723976461535756417387873539325012429106808665 * 13080779904379777058354403703269866822356090557184164692626184789586611280536653408879922405967585333017033782174427742877272024665817662507799675702232297242624 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P06LogY) * q11EdgeS000G008082P06LogP6) / ((1 : Rat) - (q11EdgeS000G008082P06LogY ^ 2))))) = N3.frac (-56014143696597441330139209303347292841345336788149212134372214287953573085530275833222569243383455071336153374445871411593281207941184783849004188032540166842967) (5036100263186214167466445425758898726607094864515903406661081143990845343006611562418770126297520353211558006137154681007749729496339800065502875145359434438410240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G008082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5036100263186214167466445425758898726607094864515903406661081143990845343006611562418770126297520353211558006137154681007749729496339800065502875145359434438410240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (480279947584744850870747129989518997822484480334844914117916216277203115749989658586384785299064669915347862828937023258948300313600521093893325342689460224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-56014143696597441330139209303347292841345336788149212134372214287953573085530275833222569243383455071336153374445871411593281207941184783849004188032540166842967 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5036100263186214167466445425758898726607094864515903406661081143990845343006611562418770126297520353211558006137154681007749729496339800065502875145359434438410240) * (480279947584744850870747129989518997822484480334844914117916216277203115749989658586384785299064669915347862828937023258948300313600521093893325342689460224000000000000000000000 : Int) = (327562766527950806031238079879394584493986538510771591553113806093272999025281283933446171881036249737560312725529343257888857339390175210098664275886093730116594496480841395033 : Int) * 5036100263186214167466445425758898726607094864515903406661081143990845343006611562418770126297520353211558006137154681007749729496339800065502875145359434438410240 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P06LogY) * q11EdgeS000G008082P06LogP6) / ((1 : Rat) - (q11EdgeS000G008082P06LogY ^ 2))))) + ((q11EdgeS000G008082P06LogK : Rat) * L2.lo)) = N3.frac (327562766527950806031238079879394584493986538510771591553113806093272999025281283933446171881036249737560312725529343257888857339390175210098664275886093730116594496480841395033) (480279947584744850870747129989518997822484480334844914117916216277203115749989658586384785299064669915347862828937023258948300313600521093893325342689460224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2106178473367242990234730019577352889108372372717842872596736358736146812479013993427414006051723976461535756417387873539325012429106808665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13080779904379777058354403703269866822356090557184164692626184789586611280536653408879922405967585333017033782174427742877272024665817662507799675702232297242624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1678700087728738055822148475252966242202364954838634468887027047996948447668870520806256708765840117737186002045718227002583243165446600021834291715119811479470080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-23426019636716418399728797591821000086042333774483308125861075408375444888227041512474117555954311625603628181224487922063654012980298152 : Int) * 13080779904379777058354403703269866822356090557184164692626184789586611280536653408879922405967585333017033782174427742877272024665817662507799675702232297242624 + (127312853366909746489998671954611243537830729494781215055850833081395114413970244857025955413655779905997513384772544793687264077783 : Int) * 2106178473367242990234730019577352889108372372717842872596736358736146812479013993427414006051723976461535756417387873539325012429106808665) * (1678700087728738055822148475252966242202364954838634468887027047996948447668870520806256708765840117737186002045718227002583243165446600021834291715119811479470080 : Int) = (-18671381232199147110046403068438798582941610663616744909773852254607970458182913413405809256903072324193021611511961914359443560107699825858048232297782275650019 : Int) * 2106178473367242990234730019577352889108372372717842872596736358736146812479013993427414006051723976461535756417387873539325012429106808665 * 13080779904379777058354403703269866822356090557184164692626184789586611280536653408879922405967585333017033782174427742877272024665817662507799675702232297242624 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P06LogY) * q11EdgeS000G008082P06LogP6) / ((1 : Rat) - (q11EdgeS000G008082P06LogY ^ 2))))) = N3.frac (-18671381232199147110046403068438798582941610663616744909773852254607970458182913413405809256903072324193021611511961914359443560107699825858048232297782275650019) (1678700087728738055822148475252966242202364954838634468887027047996948447668870520806256708765840117737186002045718227002583243165446600021834291715119811479470080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1678700087728738055822148475252966242202364954838634468887027047996948447668870520806256708765840117737186002045718227002583243165446600021834291715119811479470080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087350042953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1678700087728738055822148475252966242202364954838634468887027047996948447668870520806256708765840117737186002045718227002583243165446600021834291715119811479470080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-18671381232199147110046403068438798582941610663616744909773852254607970458182913413405809256903072324193021611511961914359443560107699825858048232297782275650019 : Int) * 1087350042953 + (1 : Int) * 1678700087728738055822148475252966242202364954838634468887027047996948447668870520806256708765840117737186002045718227002583243165446600021834291715119811479470080) * (1678700087728738055822148475252966242202364954838634468887027047996948447668870520806256708765840117737186002045718227002583243165446600021834291715119811479470080 : Int) = (-18671381230655301962287211065751922798839352248517596290575890394602478872970177506819866253067833564795560182038448122231903840837575504015222459633103121330659 : Int) * 1678700087728738055822148475252966242202364954838634468887027047996948447668870520806256708765840117737186002045718227002583243165446600021834291715119811479470080 * 1087350042953 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P06LogY) * q11EdgeS000G008082P06LogP6) / ((1 : Rat) - (q11EdgeS000G008082P06LogY ^ 2))))) + ((q11EdgeS000G008082P06LogUp - q11EdgeS000G008082P06LogDown) / q11EdgeS000G008082P06LogDown)) = N3.frac (-18671381230655301962287211065751922798839352248517596290575890394602478872970177506819866253067833564795560182038448122231903840837575504015222459633103121330659) (1678700087728738055822148475252966242202364954838634468887027047996948447668870520806256708765840117737186002045718227002583243165446600021834291715119811479470080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G008082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1678700087728738055822148475252966242202364954838634468887027047996948447668870520806256708765840117737186002045718227002583243165446600021834291715119811479470080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (160093315861581616956915709996506332607494826778281638039305405425734371916663219528794928433021556638449287609645674419649433437866840364631108447563153408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-18671381230655301962287211065751922798839352248517596290575890394602478872970177506819866253067833564795560182038448122231903840837575504015222459633103121330659 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1678700087728738055822148475252966242202364954838634468887027047996948447668870520806256708765840117737186002045718227002583243165446600021834291715119811479470080) * (160093315861581616956915709996506332607494826778281638039305405425734371916663219528794928433021556638449287609645674419649433437866840364631108447563153408000000000000000000000 : Int) = (109187588842797501223832088624491319558333015808202859428190557522750228949629920332423094021176695251067119208001283447200450656466469337585934208429493484319810065668878774669 : Int) * 1678700087728738055822148475252966242202364954838634468887027047996948447668870520806256708765840117737186002045718227002583243165446600021834291715119811479470080 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P06LogY) * q11EdgeS000G008082P06LogP6) / ((1 : Rat) - (q11EdgeS000G008082P06LogY ^ 2))))) + ((q11EdgeS000G008082P06LogUp - q11EdgeS000G008082P06LogDown) / q11EdgeS000G008082P06LogDown)) + ((q11EdgeS000G008082P06LogK : Rat) * L2.hi)) = N3.frac (109187588842797501223832088624491319558333015808202859428190557522750228949629920332423094021176695251067119208001283447200450656466469337585934208429493484319810065668878774669) (160093315861581616956915709996506332607494826778281638039305405425734371916663219528794928433021556638449287609645674419649433437866840364631108447563153408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (480279947584744850870747129989518997822484480334844914117916216277203115749989658586384785299064669915347862828937023258948300313600521093893325342689460224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749894040830 : Int) * 480279947584744850870747129989518997822484480334844914117916216277203115749989658586384785299064669915347862828937023258948300313600521093893325342689460224000000000000000000000 ≤ (327562766527950806031238079879394584493986538510771591553113806093272999025281283933446171881036249737560312725529343257888857339390175210098664275886093730116594496480841395033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12123457057510163824176533227450253150659439043866375497358561410324765874444225046461432297049359926235891489192108299285058944107573347615434735687503175373025850816471236608 rfl
  have hInt115 : (327562766527950806031238079879394584493986538510771591553113806093272999025281283933446171881036249737560312725529343257888857339390175210098664275886093730116594496480841395033 : Int) * 1099511627776 < ((749894040830 : Int)+1) * 480279947584744850870747129989518997822484480334844914117916216277203115749989658586384785299064669915347862828937023258948300313600521093893325342689460224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468156490527234687046570596762068744671825041290978538620557654866878349875545433539923353002015309989111971339744914959663241369492947746277890607001957048626974149183528763391 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P06LogY) * q11EdgeS000G008082P06LogP6) / ((1 : Rat) - (q11EdgeS000G008082P06LogY ^ 2))))) + ((q11EdgeS000G008082P06LogK : Rat) * L2.lo))) = N3.frac (749894040830) 1099511627776 := root129_rdn_cert (749894040830 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (160093315861581616956915709996506332607494826778281638039305405425734371916663219528794928433021556638449287609645674419649433437866840364631108447563153408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749894040832 : Int)-1) * 160093315861581616956915709996506332607494826778281638039305405425734371916663219528794928433021556638449287609645674419649433437866840364631108447563153408000000000000000000000 < (109187588842797501223832088624491319558333015808202859428190557522750228949629920332423094021176695251067119208001283447200450656466469337585934208429493484319810065668878774669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5831733632620488070868935850127267666263323243058004947406352449884342893654494980291567880628054150031323837407584290482391797063613362242057281791495418738355761128505606143 rfl
  have hInt119 : (109187588842797501223832088624491319558333015808202859428190557522750228949629920332423094021176695251067119208001283447200450656466469337585934208429493484319810065668878774669 : Int) * 1099511627776 ≤ (749894040832 : Int) * 160093315861581616956915709996506332607494826778281638039305405425734371916663219528794928433021556638449287609645674419649433437866840364631108447563153408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154261582228961128886046774146379064941231503535223633091899052975850029023008724548503360552393502488417963772238090129167041640803227002389051165771657989261644238871494393856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P06LogY) * q11EdgeS000G008082P06LogP6) / ((1 : Rat) - (q11EdgeS000G008082P06LogY ^ 2))))) + ((q11EdgeS000G008082P06LogUp - q11EdgeS000G008082P06LogDown) / q11EdgeS000G008082P06LogDown)) + ((q11EdgeS000G008082P06LogK : Rat) * L2.hi))) = N3.frac (749894040832) 1099511627776 := root129_rup_cert (749894040832 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G008082P06LogPositive.lo = N3.frac (374947020415) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G008082P06LogPositive.hi = N3.frac (2929273597) (4294967296) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749894040830 : Int) * 549755813888 = (374947020415 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P06LogY) * q11EdgeS000G008082P06LogP6) / ((1 : Rat) - (q11EdgeS000G008082P06LogY ^ 2))))) + ((q11EdgeS000G008082P06LogK : Rat) * L2.lo))) = q11EdgeS000G008082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749894040832 : Int) * 4294967296 = (2929273597 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G008082P06LogY * q11EdgeS000G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P06LogY) * q11EdgeS000G008082P06LogP6) / ((1 : Rat) - (q11EdgeS000G008082P06LogY ^ 2))))) + ((q11EdgeS000G008082P06LogUp - q11EdgeS000G008082P06LogDown) / q11EdgeS000G008082P06LogDown)) + ((q11EdgeS000G008082P06LogK : Rat) * L2.hi))) = q11EdgeS000G008082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G008082P06LogValue : QI := ⟨((374947020415 : Rat) / 549755813888), ((2929273597 : Rat) / 4294967296)⟩
theorem q11EdgeS000G008082P06LogValue_exact : logI q11EdgeS000G008082P06LogArgument = q11EdgeS000G008082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G008082P06LogArgument q11EdgeS000G008082P06LogK q11EdgeS000G008082P06LogPositive q11EdgeS000G008082P06LogValue q11EdgeS000G008082P06LogK_exact q11EdgeS000G008082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P06LogArgument = N3.frac (49451158630352146351652711606221724539766641) (25002125246348756772881966719283316025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25002125246348756772881966719283316025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25002125246348756772881966719283316024999999 rfl
  have hInt7 : (0 : Int) * 25002125246348756772881966719283316025000000 < (49451158630352146351652711606221724539766641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49451158630352146351652711606221724539766640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G008082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082P06LogPositive.lo = N3.frac (374947020415) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G008082P06LogPositive.hi = N3.frac (2929273597) (4294967296) := rfl
  have hBridge11 : q11EdgeS000G008082P06LogValue.lo = N3.frac (374947020415) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G008082P06LogValue.hi = N3.frac (2929273597) (4294967296) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (374947020415 : Int) * 549755813888 = (374947020415 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G008082P06LogPositive.lo = q11EdgeS000G008082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2929273597 : Int) * 4294967296 = (2929273597 : Int) * 4294967296 := rfl
  have hBridge20 : q11EdgeS000G008082P06LogPositive.hi = q11EdgeS000G008082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G008082P06AtanMagnitude : Rat := ((7031755559359821375129 : Rat) / 74648400950000000000)
def q11EdgeS000G008082P06AtanReduced : Rat := ((74648400950000000000 : Rat) / 7031755559359821375129)
def q11EdgeS000G008082P06AtanRatio : Rat := ((74648400950000000000 : Rat) / 7031755559359821375129)
def q11EdgeS000G008082P06AtanDown : Rat := ((11672303473 : Rat) / 1099511627776)
def q11EdgeS000G008082P06AtanUp : Rat := ((5836151737 : Rat) / 549755813888)
def q11EdgeS000G008082P06AtanIndex : Nat := 0
theorem q11EdgeS000G008082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G008082P06AtanArgument = q11EdgeS000G008082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G008082P06AtanArgument = N3.frac (7031755559359821375129) (74648400950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt5 : (0 : Int) * 74648400950000000000 ≤ (7031755559359821375129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7031755559359821375129 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G008082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G008082P06AtanMagnitude = N3.frac (7031755559359821375129) (74648400950000000000) := rfl
  have hInt8 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7031755559359821375129 : Int) * 74648400950000000000 = (7031755559359821375129 : Int) * 74648400950000000000 := rfl
  have hBridge11 : q11EdgeS000G008082P06AtanArgument = q11EdgeS000G008082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G008082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G008082P06AtanMagnitude = q11EdgeS000G008082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G008082P06AtanMagnitude = N3.frac (7031755559359821375129) (74648400950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt5 : (1 : Int) * 74648400950000000000 < (7031755559359821375129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6957107158409821375128 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G008082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7031755559359821375129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7031755559359821375129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 74648400950000000000 * (7031755559359821375129 : Int) = (74648400950000000000 : Int) * 1 * (7031755559359821375129 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G008082P06AtanMagnitude) = N3.frac (74648400950000000000) (7031755559359821375129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G008082P06AtanReduced = N3.frac (74648400950000000000) (7031755559359821375129) := rfl
  have hInt14 : (7031755559359821375129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7031755559359821375129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (74648400950000000000 : Int) * 7031755559359821375129 = (74648400950000000000 : Int) * 7031755559359821375129 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G008082P06AtanMagnitude) = q11EdgeS000G008082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G008082P06AtanIndex_exact : atIdx q11EdgeS000G008082P06AtanReduced = q11EdgeS000G008082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G008082P06AtanReduced = N3.frac (74648400950000000000) (7031755559359821375129) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7031755559359821375129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7031755559359821375128 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (74648400950000000000 : Int) * 8 < (1 : Int) * 7031755559359821375129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6434568351759821375128 rfl
  have hBridge13 : q11EdgeS000G008082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G008082P06AtanIndex]
theorem q11EdgeS000G008082P06AtanRatio_exact : (q11EdgeS000G008082P06AtanReduced - (q11EdgeS000G008082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G008082P06AtanReduced * ((q11EdgeS000G008082P06AtanIndex : Rat) / 4)) = q11EdgeS000G008082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G008082P06AtanReduced = N3.frac (74648400950000000000) (7031755559359821375129) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G008082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G008082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G008082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G008082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7031755559359821375129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7031755559359821375129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((74648400950000000000 : Int) * 1 - (0 : Int) * 7031755559359821375129) * (7031755559359821375129 : Int) = (74648400950000000000 : Int) * 7031755559359821375129 * 1 := rfl
  have hBridge16 : (q11EdgeS000G008082P06AtanReduced - ((q11EdgeS000G008082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (74648400950000000000) (7031755559359821375129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7031755559359821375129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74648400950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7031755559359821375129 * 1 := rfl
  have hBridge22 : (q11EdgeS000G008082P06AtanReduced * ((q11EdgeS000G008082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G008082P06AtanReduced * ((q11EdgeS000G008082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7031755559359821375129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7031755559359821375129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (74648400950000000000 : Int) * 1 * (7031755559359821375129 : Int) = (74648400950000000000 : Int) * 7031755559359821375129 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082P06AtanReduced - ((q11EdgeS000G008082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082P06AtanReduced * ((q11EdgeS000G008082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (74648400950000000000) (7031755559359821375129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G008082P06AtanRatio = N3.frac (74648400950000000000) (7031755559359821375129) := rfl
  have hInt35 : (7031755559359821375129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7031755559359821375129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (74648400950000000000 : Int) * 7031755559359821375129 = (74648400950000000000 : Int) * 7031755559359821375129 := rfl
  have hBridge38 : ((q11EdgeS000G008082P06AtanReduced - ((q11EdgeS000G008082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082P06AtanReduced * ((q11EdgeS000G008082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G008082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G008082P06AtanDown_exact : rdn q11EdgeS000G008082P06AtanRatio = q11EdgeS000G008082P06AtanDown := by
  have hBridge1 : q11EdgeS000G008082P06AtanRatio = N3.frac (74648400950000000000) (7031755559359821375129) := rfl
  have hInt2 : 0 < (7031755559359821375129 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11672303473 : Int) * 7031755559359821375129 ≤ (74648400950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2607304093622137476983 rfl
  have hInt4 : (74648400950000000000 : Int) * 1099511627776 < ((11672303473 : Int)+1) * 7031755559359821375129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4424451465737683898145 rfl
  have hBridge5 : (rdn q11EdgeS000G008082P06AtanRatio) = N3.frac (11672303473) 1099511627776 := root129_rdn_cert (11672303473 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082P06AtanDown = N3.frac (11672303473) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11672303473 : Int) * 1099511627776 = (11672303473 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G008082P06AtanRatio) = q11EdgeS000G008082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G008082P06AtanUp_exact : rup q11EdgeS000G008082P06AtanRatio = q11EdgeS000G008082P06AtanUp := by
  have hBridge1 : q11EdgeS000G008082P06AtanRatio = N3.frac (74648400950000000000) (7031755559359821375129) := rfl
  have hInt2 : 0 < (7031755559359821375129 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11672303474 : Int)-1) * 7031755559359821375129 < (74648400950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2607304093622137476982 rfl
  have hInt4 : (74648400950000000000 : Int) * 1099511627776 ≤ (11672303474 : Int) * 7031755559359821375129 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4424451465737683898146 rfl
  have hBridge5 : (rup q11EdgeS000G008082P06AtanRatio) = N3.frac (11672303474) 1099511627776 := root129_rup_cert (11672303474 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082P06AtanUp = N3.frac (5836151737) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11672303474 : Int) * 549755813888 = (5836151737 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G008082P06AtanRatio) = q11EdgeS000G008082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G008082P06AtanH0 : Rat := ((8947159730774924443712436896915126089141699874353649274277470141565126798212309662135531223866261548019069219417629177170853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G008082P06AtanH1 : Rat := ((2466898220984696820540449300044599876218278216317748912457534981041372399695771261420230218571574203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G008082P06AtanH2 : Rat := ((1224326460683054013299768937600486106834748372461743605990472066570005213413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G008082P06AtanH3 : Rat := ((144675980804646376343368019430809015436248246479999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G008082P06AtanH4 : Rat := ((13296957831745628651012375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G008082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082P06AtanP1 : Rat := ((136242668365807861729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G008082P06AtanP2 : Rat := ((18562064683435502248483497646743182869441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G008082P06AtanP3 : Rat := ((2528945222849977423376319036566932652042664634865834787523489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G008082P06AtanP4 : Rat := ((344550245312043532301074906162284671552075274115445487659132818449202558451652481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G008082P06AtanP5 : Rat := ((46942444807406491868643675405819659099243117448177364943863985484728012971191032732654439101207799649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G008082P06AtanP6 : Rat := ((6395563940175721972033287891196621526153794919462878933199472450005186390713921447310539267503640728461897342897726733121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G008082P06AtanH6_exact : hsum (-q11EdgeS000G008082P06AtanDown ^ 2) 6 0 = q11EdgeS000G008082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G008082P06AtanDown = N3.frac (11672303473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11672303473 : Int) * (11672303473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136242668365807861729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P06AtanDown ^ 2) = (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) := pow_two q11EdgeS000G008082P06AtanDown
  have hBridge8 : (q11EdgeS000G008082P06AtanDown ^ 2) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P06AtanDown ^ 2)) = N3.frac (-136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G008082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G008082P06AtanH5_exact : hsum (-q11EdgeS000G008082P06AtanDown ^ 2) 5 1 = q11EdgeS000G008082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G008082P06AtanDown = N3.frac (11672303473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11672303473 : Int) * (11672303473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136242668365807861729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P06AtanDown ^ 2) = (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) := pow_two q11EdgeS000G008082P06AtanDown
  have hBridge8 : (q11EdgeS000G008082P06AtanDown ^ 2) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P06AtanDown ^ 2)) = N3.frac (-136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-136242668365807861729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P06AtanDown ^ 2)) * q11EdgeS000G008082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082P06AtanDown ^ 2)) * q11EdgeS000G008082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082P06AtanDown ^ 2)) * q11EdgeS000G008082P06AtanH6)) = q11EdgeS000G008082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P06AtanDown ^ 2) 5 0 q11EdgeS000G008082P06AtanH6 q11EdgeS000G008082P06AtanH5 q11EdgeS000G008082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_151ff0b6862a81d1 : q11EdgeS000G008082P06AtanH4 = N3.frac (13296957831745628651012375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G008082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P06AtanH4_exact : hsum (-q11EdgeS000G008082P06AtanDown ^ 2) 4 2 = q11EdgeS000G008082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G008082P06AtanDown = N3.frac (11672303473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11672303473 : Int) * (11672303473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136242668365807861729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P06AtanDown ^ 2) = (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) := pow_two q11EdgeS000G008082P06AtanDown
  have hBridge8 : (q11EdgeS000G008082P06AtanDown ^ 2) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P06AtanDown ^ 2)) = N3.frac (-136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P06AtanH4 = N3.frac (13296957831745628651012375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_151ff0b6862a81d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-136242668365807861729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-136242668365807861729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P06AtanDown ^ 2)) * q11EdgeS000G008082P06AtanH5) = N3.frac (-136242668365807861729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-136242668365807861729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296957831745628651012375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082P06AtanDown ^ 2)) * q11EdgeS000G008082P06AtanH5)) = N3.frac (13296957831745628651012375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296957831745628651012375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296957831745628651012375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082P06AtanDown ^ 2)) * q11EdgeS000G008082P06AtanH5)) = q11EdgeS000G008082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P06AtanDown ^ 2) 4 1 q11EdgeS000G008082P06AtanH5 q11EdgeS000G008082P06AtanH4 q11EdgeS000G008082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_278738c03569717c : q11EdgeS000G008082P06AtanH3 = N3.frac (144675980804646376343368019430809015436248246479999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G008082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P06AtanH3_exact : hsum (-q11EdgeS000G008082P06AtanDown ^ 2) 3 3 = q11EdgeS000G008082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G008082P06AtanDown = N3.frac (11672303473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11672303473 : Int) * (11672303473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136242668365807861729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P06AtanDown ^ 2) = (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) := pow_two q11EdgeS000G008082P06AtanDown
  have hBridge8 : (q11EdgeS000G008082P06AtanDown ^ 2) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P06AtanDown ^ 2)) = N3.frac (-136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P06AtanH3 = N3.frac (144675980804646376343368019430809015436248246479999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_278738c03569717c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P06AtanH4 = N3.frac (13296957831745628651012375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_151ff0b6862a81d1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-136242668365807861729 : Int) * (13296957831745628651012375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1811613016144651256682715443286215669867896375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P06AtanDown ^ 2)) * q11EdgeS000G008082P06AtanH4) = N3.frac (-1811613016144651256682715443286215669867896375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1811613016144651256682715443286215669867896375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144675980804646376343368019430809015436248246479999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082P06AtanDown ^ 2)) * q11EdgeS000G008082P06AtanH4)) = N3.frac (144675980804646376343368019430809015436248246479999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144675980804646376343368019430809015436248246479999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144675980804646376343368019430809015436248246479999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082P06AtanDown ^ 2)) * q11EdgeS000G008082P06AtanH4)) = q11EdgeS000G008082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P06AtanDown ^ 2) 3 2 q11EdgeS000G008082P06AtanH4 q11EdgeS000G008082P06AtanH3 q11EdgeS000G008082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c3578369d872b9b2 : q11EdgeS000G008082P06AtanH2 = N3.frac (1224326460683054013299768937600486106834748372461743605990472066570005213413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G008082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P06AtanH2_exact : hsum (-q11EdgeS000G008082P06AtanDown ^ 2) 2 4 = q11EdgeS000G008082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G008082P06AtanDown = N3.frac (11672303473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11672303473 : Int) * (11672303473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136242668365807861729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P06AtanDown ^ 2) = (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) := pow_two q11EdgeS000G008082P06AtanDown
  have hBridge8 : (q11EdgeS000G008082P06AtanDown ^ 2) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P06AtanDown ^ 2)) = N3.frac (-136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P06AtanH2 = N3.frac (1224326460683054013299768937600486106834748372461743605990472066570005213413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c3578369d872b9b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P06AtanH3 = N3.frac (144675980804646376343368019430809015436248246479999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_278738c03569717c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-136242668365807861729 : Int) * (144675980804646376343368019430809015436248246479999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-19711041673265420291246082871284926739593614612066397560206185156058271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P06AtanDown ^ 2)) * q11EdgeS000G008082P06AtanH3) = N3.frac (-19711041673265420291246082871284926739593614612066397560206185156058271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-19711041673265420291246082871284926739593614612066397560206185156058271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224326460683054013299768937600486106834748372461743605990472066570005213413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082P06AtanDown ^ 2)) * q11EdgeS000G008082P06AtanH3)) = N3.frac (1224326460683054013299768937600486106834748372461743605990472066570005213413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224326460683054013299768937600486106834748372461743605990472066570005213413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224326460683054013299768937600486106834748372461743605990472066570005213413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082P06AtanDown ^ 2)) * q11EdgeS000G008082P06AtanH3)) = q11EdgeS000G008082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P06AtanDown ^ 2) 2 3 q11EdgeS000G008082P06AtanH3 q11EdgeS000G008082P06AtanH2 q11EdgeS000G008082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_95f09e23f6447ac2 : q11EdgeS000G008082P06AtanH1 = N3.frac (2466898220984696820540449300044599876218278216317748912457534981041372399695771261420230218571574203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G008082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P06AtanH1_exact : hsum (-q11EdgeS000G008082P06AtanDown ^ 2) 1 5 = q11EdgeS000G008082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G008082P06AtanDown = N3.frac (11672303473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11672303473 : Int) * (11672303473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136242668365807861729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P06AtanDown ^ 2) = (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) := pow_two q11EdgeS000G008082P06AtanDown
  have hBridge8 : (q11EdgeS000G008082P06AtanDown ^ 2) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P06AtanDown ^ 2)) = N3.frac (-136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P06AtanH1 = N3.frac (2466898220984696820540449300044599876218278216317748912457534981041372399695771261420230218571574203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_95f09e23f6447ac2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P06AtanH2 = N3.frac (1224326460683054013299768937600486106834748372461743605990472066570005213413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c3578369d872b9b2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-136242668365807861729 : Int) * (1224326460683054013299768937600486106834748372461743605990472066570005213413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-166805503954324625800770581232816147845507004185036831298075993291383580868573856290991840171077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P06AtanDown ^ 2)) * q11EdgeS000G008082P06AtanH2) = N3.frac (-166805503954324625800770581232816147845507004185036831298075993291383580868573856290991840171077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-166805503954324625800770581232816147845507004185036831298075993291383580868573856290991840171077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466898220984696820540449300044599876218278216317748912457534981041372399695771261420230218571574203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082P06AtanDown ^ 2)) * q11EdgeS000G008082P06AtanH2)) = N3.frac (2466898220984696820540449300044599876218278216317748912457534981041372399695771261420230218571574203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466898220984696820540449300044599876218278216317748912457534981041372399695771261420230218571574203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466898220984696820540449300044599876218278216317748912457534981041372399695771261420230218571574203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082P06AtanDown ^ 2)) * q11EdgeS000G008082P06AtanH2)) = q11EdgeS000G008082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P06AtanDown ^ 2) 1 4 q11EdgeS000G008082P06AtanH2 q11EdgeS000G008082P06AtanH1 q11EdgeS000G008082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f62d846cdf10fbcc : q11EdgeS000G008082P06AtanH0 = N3.frac (8947159730774924443712436896915126089141699874353649274277470141565126798212309662135531223866261548019069219417629177170853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G008082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P06AtanH0_exact : hsum (-q11EdgeS000G008082P06AtanDown ^ 2) 0 6 = q11EdgeS000G008082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G008082P06AtanDown = N3.frac (11672303473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11672303473 : Int) * (11672303473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136242668365807861729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P06AtanDown ^ 2) = (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) := pow_two q11EdgeS000G008082P06AtanDown
  have hBridge8 : (q11EdgeS000G008082P06AtanDown ^ 2) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P06AtanDown ^ 2)) = N3.frac (-136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P06AtanH0 = N3.frac (8947159730774924443712436896915126089141699874353649274277470141565126798212309662135531223866261548019069219417629177170853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f62d846cdf10fbcc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P06AtanH1 = N3.frac (2466898220984696820540449300044599876218278216317748912457534981041372399695771261420230218571574203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_95f09e23f6447ac2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-136242668365807861729 : Int) * (2466898220984696820540449300044599876218278216317748912457534981041372399695771261420230218571574203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-336096796213819445323034075310055410730697799610197680764528848217212076045077256189925249416037906335271467940887376987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P06AtanDown ^ 2)) * q11EdgeS000G008082P06AtanH1) = N3.frac (-336096796213819445323034075310055410730697799610197680764528848217212076045077256189925249416037906335271467940887376987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-336096796213819445323034075310055410730697799610197680764528848217212076045077256189925249416037906335271467940887376987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947159730774924443712436896915126089141699874353649274277470141565126798212309662135531223866261548019069219417629177170853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082P06AtanDown ^ 2)) * q11EdgeS000G008082P06AtanH1)) = N3.frac (8947159730774924443712436896915126089141699874353649274277470141565126798212309662135531223866261548019069219417629177170853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947159730774924443712436896915126089141699874353649274277470141565126798212309662135531223866261548019069219417629177170853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947159730774924443712436896915126089141699874353649274277470141565126798212309662135531223866261548019069219417629177170853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082P06AtanDown ^ 2)) * q11EdgeS000G008082P06AtanH1)) = q11EdgeS000G008082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P06AtanDown ^ 2) 0 5 q11EdgeS000G008082P06AtanH1 q11EdgeS000G008082P06AtanH0 q11EdgeS000G008082P06AtanH1_exact hBridge33
theorem q11EdgeS000G008082P06AtanP0_exact : (q11EdgeS000G008082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G008082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G008082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_33f6bd5f56898442 : q11EdgeS000G008082P06AtanP1 = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G008082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P06AtanP1_exact : (q11EdgeS000G008082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G008082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G008082P06AtanP1 = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_33f6bd5f56898442
  have hBridge2 : q11EdgeS000G008082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082P06AtanDown = N3.frac (11672303473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11672303473 : Int) * (11672303473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136242668365807861729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P06AtanDown ^ 2) = (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) := pow_two q11EdgeS000G008082P06AtanDown
  have hBridge10 : (q11EdgeS000G008082P06AtanDown ^ 2) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (136242668365807861729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136242668365807861729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P06AtanP0 * (q11EdgeS000G008082P06AtanDown ^ 2)) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (136242668365807861729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (136242668365807861729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P06AtanP0 * (q11EdgeS000G008082P06AtanDown ^ 2)) = q11EdgeS000G008082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P06AtanDown ^ 2) 0 q11EdgeS000G008082P06AtanP0 q11EdgeS000G008082P06AtanP1 q11EdgeS000G008082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_584bc92fef25913c : q11EdgeS000G008082P06AtanP2 = N3.frac (18562064683435502248483497646743182869441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G008082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P06AtanP2_exact : (q11EdgeS000G008082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G008082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G008082P06AtanP2 = N3.frac (18562064683435502248483497646743182869441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_584bc92fef25913c
  have hBridge2 : q11EdgeS000G008082P06AtanP1 = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_33f6bd5f56898442
  have hBridge3 : q11EdgeS000G008082P06AtanDown = N3.frac (11672303473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11672303473 : Int) * (11672303473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136242668365807861729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P06AtanDown ^ 2) = (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) := pow_two q11EdgeS000G008082P06AtanDown
  have hBridge10 : (q11EdgeS000G008082P06AtanDown ^ 2) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (136242668365807861729 : Int) * (136242668365807861729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (18562064683435502248483497646743182869441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P06AtanP1 * (q11EdgeS000G008082P06AtanDown ^ 2)) = N3.frac (18562064683435502248483497646743182869441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18562064683435502248483497646743182869441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (18562064683435502248483497646743182869441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P06AtanP1 * (q11EdgeS000G008082P06AtanDown ^ 2)) = q11EdgeS000G008082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P06AtanDown ^ 2) 1 q11EdgeS000G008082P06AtanP1 q11EdgeS000G008082P06AtanP2 q11EdgeS000G008082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_899a36bc8800cb1a : q11EdgeS000G008082P06AtanP3 = N3.frac (2528945222849977423376319036566932652042664634865834787523489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G008082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P06AtanP3_exact : (q11EdgeS000G008082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G008082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G008082P06AtanP3 = N3.frac (2528945222849977423376319036566932652042664634865834787523489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_899a36bc8800cb1a
  have hBridge2 : q11EdgeS000G008082P06AtanP2 = N3.frac (18562064683435502248483497646743182869441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_584bc92fef25913c
  have hBridge3 : q11EdgeS000G008082P06AtanDown = N3.frac (11672303473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11672303473 : Int) * (11672303473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136242668365807861729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P06AtanDown ^ 2) = (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) := pow_two q11EdgeS000G008082P06AtanDown
  have hBridge10 : (q11EdgeS000G008082P06AtanDown ^ 2) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18562064683435502248483497646743182869441 : Int) * (136242668365807861729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2528945222849977423376319036566932652042664634865834787523489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P06AtanP2 * (q11EdgeS000G008082P06AtanDown ^ 2)) = N3.frac (2528945222849977423376319036566932652042664634865834787523489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2528945222849977423376319036566932652042664634865834787523489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2528945222849977423376319036566932652042664634865834787523489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P06AtanP2 * (q11EdgeS000G008082P06AtanDown ^ 2)) = q11EdgeS000G008082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P06AtanDown ^ 2) 2 q11EdgeS000G008082P06AtanP2 q11EdgeS000G008082P06AtanP3 q11EdgeS000G008082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_45ae565f406c1c0e : q11EdgeS000G008082P06AtanP4 = N3.frac (344550245312043532301074906162284671552075274115445487659132818449202558451652481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G008082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P06AtanP4_exact : (q11EdgeS000G008082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G008082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G008082P06AtanP4 = N3.frac (344550245312043532301074906162284671552075274115445487659132818449202558451652481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45ae565f406c1c0e
  have hBridge2 : q11EdgeS000G008082P06AtanP3 = N3.frac (2528945222849977423376319036566932652042664634865834787523489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_899a36bc8800cb1a
  have hBridge3 : q11EdgeS000G008082P06AtanDown = N3.frac (11672303473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11672303473 : Int) * (11672303473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136242668365807861729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P06AtanDown ^ 2) = (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) := pow_two q11EdgeS000G008082P06AtanDown
  have hBridge10 : (q11EdgeS000G008082P06AtanDown ^ 2) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2528945222849977423376319036566932652042664634865834787523489 : Int) * (136242668365807861729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (344550245312043532301074906162284671552075274115445487659132818449202558451652481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P06AtanP3 * (q11EdgeS000G008082P06AtanDown ^ 2)) = N3.frac (344550245312043532301074906162284671552075274115445487659132818449202558451652481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (344550245312043532301074906162284671552075274115445487659132818449202558451652481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (344550245312043532301074906162284671552075274115445487659132818449202558451652481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P06AtanP3 * (q11EdgeS000G008082P06AtanDown ^ 2)) = q11EdgeS000G008082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P06AtanDown ^ 2) 3 q11EdgeS000G008082P06AtanP3 q11EdgeS000G008082P06AtanP4 q11EdgeS000G008082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fb8fa732709c604d : q11EdgeS000G008082P06AtanP5 = N3.frac (46942444807406491868643675405819659099243117448177364943863985484728012971191032732654439101207799649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G008082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P06AtanP5_exact : (q11EdgeS000G008082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G008082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G008082P06AtanP5 = N3.frac (46942444807406491868643675405819659099243117448177364943863985484728012971191032732654439101207799649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fb8fa732709c604d
  have hBridge2 : q11EdgeS000G008082P06AtanP4 = N3.frac (344550245312043532301074906162284671552075274115445487659132818449202558451652481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45ae565f406c1c0e
  have hBridge3 : q11EdgeS000G008082P06AtanDown = N3.frac (11672303473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11672303473 : Int) * (11672303473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136242668365807861729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P06AtanDown ^ 2) = (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) := pow_two q11EdgeS000G008082P06AtanDown
  have hBridge10 : (q11EdgeS000G008082P06AtanDown ^ 2) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (344550245312043532301074906162284671552075274115445487659132818449202558451652481 : Int) * (136242668365807861729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (46942444807406491868643675405819659099243117448177364943863985484728012971191032732654439101207799649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P06AtanP4 * (q11EdgeS000G008082P06AtanDown ^ 2)) = N3.frac (46942444807406491868643675405819659099243117448177364943863985484728012971191032732654439101207799649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46942444807406491868643675405819659099243117448177364943863985484728012971191032732654439101207799649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (46942444807406491868643675405819659099243117448177364943863985484728012971191032732654439101207799649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P06AtanP4 * (q11EdgeS000G008082P06AtanDown ^ 2)) = q11EdgeS000G008082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P06AtanDown ^ 2) 4 q11EdgeS000G008082P06AtanP4 q11EdgeS000G008082P06AtanP5 q11EdgeS000G008082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5879767f14249b0f : q11EdgeS000G008082P06AtanP6 = N3.frac (6395563940175721972033287891196621526153794919462878933199472450005186390713921447310539267503640728461897342897726733121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G008082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P06AtanP6_exact : (q11EdgeS000G008082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G008082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G008082P06AtanP6 = N3.frac (6395563940175721972033287891196621526153794919462878933199472450005186390713921447310539267503640728461897342897726733121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5879767f14249b0f
  have hBridge2 : q11EdgeS000G008082P06AtanP5 = N3.frac (46942444807406491868643675405819659099243117448177364943863985484728012971191032732654439101207799649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fb8fa732709c604d
  have hBridge3 : q11EdgeS000G008082P06AtanDown = N3.frac (11672303473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11672303473 : Int) * (11672303473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (136242668365807861729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P06AtanDown ^ 2) = (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanDown) := pow_two q11EdgeS000G008082P06AtanDown
  have hBridge10 : (q11EdgeS000G008082P06AtanDown ^ 2) = N3.frac (136242668365807861729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46942444807406491868643675405819659099243117448177364943863985484728012971191032732654439101207799649 : Int) * (136242668365807861729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6395563940175721972033287891196621526153794919462878933199472450005186390713921447310539267503640728461897342897726733121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P06AtanP5 * (q11EdgeS000G008082P06AtanDown ^ 2)) = N3.frac (6395563940175721972033287891196621526153794919462878933199472450005186390713921447310539267503640728461897342897726733121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6395563940175721972033287891196621526153794919462878933199472450005186390713921447310539267503640728461897342897726733121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6395563940175721972033287891196621526153794919462878933199472450005186390713921447310539267503640728461897342897726733121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P06AtanP5 * (q11EdgeS000G008082P06AtanDown ^ 2)) = q11EdgeS000G008082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P06AtanDown ^ 2) 5 q11EdgeS000G008082P06AtanP5 q11EdgeS000G008082P06AtanP6 q11EdgeS000G008082P06AtanP5_exact hBridge19
def q11EdgeS000G008082P06AtanSeries : QI := ⟨((1641287895513986023771622242965279452645780964835016732487180663045350545434794101057114638111010748384539204967571321988112630659150331484123590589785822598727 : Rat) / (45045 * 2 ^ 520)), ((1641287895654605187220606630359038411458855705892089345304103238084901610774996242312020330615386852850145194929984157088834876729952110013628012936831198161337 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G008082P06AtanShifted : QI := ⟨((1641287895513986023771622242965279452645780964835016732487180663045350545434794101057114638111010748384539204967571321988112630659150331484123590589785822598727 : Rat) / (45045 * 2 ^ 520)), ((1641287895654605187220606630359038411458855705892089345304103238084901610774996242312020330615386852850145194929984157088834876729952110013628012936831198161337 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G008082P06AtanPositive : QI := ⟨((4600969513453814222358946779040657846684904360144095399443307670052447518155837649508384620123637846791740249634652402995189098769552007803389824583542828341305760038958499307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4600969513456496320065208345467797457840251689184501168915366478527502050125969259569122948566111156244469622374375625464005913705949081866790280482221864789096926206426249749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G008082P06AtanValue : QI := ⟨((857718480577 : Rat) / 549755813888), ((428859240289 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_70ae7bc4d24878ee : q11EdgeS000G008082P06AtanSeries.lo = N3.frac (1641287895513986023771622242965279452645780964835016732487180663045350545434794101057114638111010748384539204967571321988112630659150331484123590589785822598727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a764f0d18565b630 : q11EdgeS000G008082P06AtanSeries.hi = N3.frac (1641287895654605187220606630359038411458855705892089345304103238084901610774996242312020330615386852850145194929984157088834876729952110013628012936831198161337) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P06AtanSeries_exact : atser q11EdgeS000G008082P06AtanRatio = q11EdgeS000G008082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G008082P06AtanRatio q11EdgeS000G008082P06AtanDown q11EdgeS000G008082P06AtanUp q11EdgeS000G008082P06AtanH0 q11EdgeS000G008082P06AtanP6 q11EdgeS000G008082P06AtanSeries
    q11EdgeS000G008082P06AtanDown_exact q11EdgeS000G008082P06AtanUp_exact q11EdgeS000G008082P06AtanH0_exact q11EdgeS000G008082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P06AtanDown = N3.frac (11672303473) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G008082P06AtanUp = N3.frac (5836151737) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G008082P06AtanH0 = N3.frac (8947159730774924443712436896915126089141699874353649274277470141565126798212309662135531223866261548019069219417629177170853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f62d846cdf10fbcc
  have hBridge7 : q11EdgeS000G008082P06AtanP6 = N3.frac (6395563940175721972033287891196621526153794919462878933199472450005186390713921447310539267503640728461897342897726733121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5879767f14249b0f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (11672303473 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11672303473 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G008082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11672303473 : Int) * (8947159730774924443712436896915126089141699874353649274277470141565126798212309662135531223866261548019069219417629177170853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (104433963599009895565657270205155769236521571032541764054372844299044431182458912260696017701034105154469337920035792082117479786272469 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanH0) = N3.frac (104433963599009895565657270205155769236521571032541764054372844299044431182458912260696017701034105154469337920035792082117479786272469) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11672303473 : Int) * (6395563940175721972033287891196621526153794919462878933199472450005186390713921447310539267503640728461897342897726733121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (74650963190706643804446555124023171565591500770576317066562737279963355976342440258891994001585621714970054303674607630813192429233 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanP6) = N3.frac (74650963190706643804446555124023171565591500770576317066562737279963355976342440258891994001585621714970054303674607630813192429233) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (74650963190706643804446555124023171565591500770576317066562737279963355976342440258891994001585621714970054303674607630813192429233 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (74650963190706643804446555124023171565591500770576317066562737279963355976342440258891994001585621714970054303674607630813192429233 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanP6) / (13 : Rat)) = N3.frac (74650963190706643804446555124023171565591500770576317066562737279963355976342440258891994001585621714970054303674607630813192429233) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((104433963599009895565657270205155769236521571032541764054372844299044431182458912260696017701034105154469337920035792082117479786272469 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (74650963190706643804446555124023171565591500770576317066562737279963355976342440258891994001585621714970054303674607630813192429233 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1641287895513986023771622242965279452645780964835016732487180663045350545434794101057114638111010748384539204967571321988112630659150331484123590589785822598727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanH0) - ((q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanP6) / (13 : Rat))) = N3.frac (1641287895513986023771622242965279452645780964835016732487180663045350545434794101057114638111010748384539204967571321988112630659150331484123590589785822598727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((104433963599009895565657270205155769236521571032541764054372844299044431182458912260696017701034105154469337920035792082117479786272469 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (74650963190706643804446555124023171565591500770576317066562737279963355976342440258891994001585621714970054303674607630813192429233 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1641287895513986023771622760296454364242822529649643741967759612594450885528671372336883988257067664437650199089089752976471115401626655949154472125209357183417 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanH0) + ((q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanP6) / (13 : Rat))) = N3.frac (1641287895513986023771622760296454364242822529649643741967759612594450885528671372336883988257067664437650199089089752976471115401626655949154472125209357183417) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5836151737 : Int) * 1099511627776 - (11672303473 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G008082P06AtanUp - q11EdgeS000G008082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1641287895513986023771622760296454364242822529649643741967759612594450885528671372336883988257067664437650199089089752976471115401626655949154472125209357183417 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1641287895654605187220606630359038411458855705892089345304103238084901610774996242312020330615386852850145194929984157088834876729952110013628012936831198161337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanH0) + ((q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G008082P06AtanUp - q11EdgeS000G008082P06AtanDown)) = N3.frac (1641287895654605187220606630359038411458855705892089345304103238084901610774996242312020330615386852850145194929984157088834876729952110013628012936831198161337) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G008082P06AtanSeries.lo = N3.frac (1641287895513986023771622242965279452645780964835016732487180663045350545434794101057114638111010748384539204967571321988112630659150331484123590589785822598727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70ae7bc4d24878ee
  have hBridge52 : q11EdgeS000G008082P06AtanSeries.hi = N3.frac (1641287895654605187220606630359038411458855705892089345304103238084901610774996242312020330615386852850145194929984157088834876729952110013628012936831198161337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a764f0d18565b630
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1641287895513986023771622242965279452645780964835016732487180663045350545434794101057114638111010748384539204967571321988112630659150331484123590589785822598727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1641287895513986023771622242965279452645780964835016732487180663045350545434794101057114638111010748384539204967571321988112630659150331484123590589785822598727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanH0) - ((q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanP6) / (13 : Rat))) = q11EdgeS000G008082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1641287895654605187220606630359038411458855705892089345304103238084901610774996242312020330615386852850145194929984157088834876729952110013628012936831198161337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1641287895654605187220606630359038411458855705892089345304103238084901610774996242312020330615386852850145194929984157088834876729952110013628012936831198161337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanH0) + ((q11EdgeS000G008082P06AtanDown * q11EdgeS000G008082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G008082P06AtanUp - q11EdgeS000G008082P06AtanDown)) = q11EdgeS000G008082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0be41c41b3bf3ca4 : q11EdgeS000G008082P06AtanShifted.lo = N3.frac (1641287895513986023771622242965279452645780964835016732487180663045350545434794101057114638111010748384539204967571321988112630659150331484123590589785822598727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d96139b29c47bff7 : q11EdgeS000G008082P06AtanShifted.hi = N3.frac (1641287895654605187220606630359038411458855705892089345304103238084901610774996242312020330615386852850145194929984157088834876729952110013628012936831198161337) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P06AtanShifted_exact : atanS q11EdgeS000G008082P06AtanReduced = q11EdgeS000G008082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G008082P06AtanReduced q11EdgeS000G008082P06AtanRatio q11EdgeS000G008082P06AtanIndex q11EdgeS000G008082P06AtanSeries q11EdgeS000G008082P06AtanShifted
    q11EdgeS000G008082P06AtanIndex_exact q11EdgeS000G008082P06AtanRatio_exact q11EdgeS000G008082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P06AtanSeries.lo = N3.frac (1641287895513986023771622242965279452645780964835016732487180663045350545434794101057114638111010748384539204967571321988112630659150331484123590589785822598727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70ae7bc4d24878ee
  have hBridge5 : q11EdgeS000G008082P06AtanSeries.hi = N3.frac (1641287895654605187220606630359038411458855705892089345304103238084901610774996242312020330615386852850145194929984157088834876729952110013628012936831198161337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a764f0d18565b630
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1641287895513986023771622242965279452645780964835016732487180663045350545434794101057114638111010748384539204967571321988112630659150331484123590589785822598727 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1641287895513986023771622242965279452645780964835016732487180663045350545434794101057114638111010748384539204967571321988112630659150331484123590589785822598727 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G008082P06AtanSeries.lo) = N3.frac (1641287895513986023771622242965279452645780964835016732487180663045350545434794101057114638111010748384539204967571321988112630659150331484123590589785822598727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1641287895654605187220606630359038411458855705892089345304103238084901610774996242312020330615386852850145194929984157088834876729952110013628012936831198161337 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1641287895654605187220606630359038411458855705892089345304103238084901610774996242312020330615386852850145194929984157088834876729952110013628012936831198161337 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G008082P06AtanSeries.hi) = N3.frac (1641287895654605187220606630359038411458855705892089345304103238084901610774996242312020330615386852850145194929984157088834876729952110013628012936831198161337) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G008082P06AtanShifted.lo = N3.frac (1641287895513986023771622242965279452645780964835016732487180663045350545434794101057114638111010748384539204967571321988112630659150331484123590589785822598727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0be41c41b3bf3ca4
  have hBridge17 : q11EdgeS000G008082P06AtanShifted.hi = N3.frac (1641287895654605187220606630359038411458855705892089345304103238084901610774996242312020330615386852850145194929984157088834876729952110013628012936831198161337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d96139b29c47bff7
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1641287895513986023771622242965279452645780964835016732487180663045350545434794101057114638111010748384539204967571321988112630659150331484123590589785822598727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1641287895513986023771622242965279452645780964835016732487180663045350545434794101057114638111010748384539204967571321988112630659150331484123590589785822598727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G008082P06AtanSeries.lo) = q11EdgeS000G008082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1641287895654605187220606630359038411458855705892089345304103238084901610774996242312020330615386852850145194929984157088834876729952110013628012936831198161337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1641287895654605187220606630359038411458855705892089345304103238084901610774996242312020330615386852850145194929984157088834876729952110013628012936831198161337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G008082P06AtanSeries.hi) = q11EdgeS000G008082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G008082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_daaeb08ba329fe80 : q11EdgeS000G008082P06AtanPositive.lo = N3.frac (4600969513453814222358946779040657846684904360144095399443307670052447518155837649508384620123637846791740249634652402995189098769552007803389824583542828341305760038958499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_68739ae2c7d5bdc3 : q11EdgeS000G008082P06AtanPositive.hi = N3.frac (4600969513456496320065208345467797457840251689184501168915366478527502050125969259569122948566111156244469622374375625464005913705949081866790280482221864789096926206426249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P06AtanPositive_exact : atanP q11EdgeS000G008082P06AtanMagnitude = q11EdgeS000G008082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G008082P06AtanMagnitude q11EdgeS000G008082P06AtanReduced q11EdgeS000G008082P06AtanShifted q11EdgeS000G008082P06AtanPositive
    q11EdgeS000G008082P06AtanReduced_exact q11EdgeS000G008082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P06AtanMagnitude = N3.frac (7031755559359821375129) (74648400950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt7 : (1 : Int) * 74648400950000000000 < (7031755559359821375129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6957107158409821375128 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G008082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G008082P06AtanShifted.lo = N3.frac (1641287895513986023771622242965279452645780964835016732487180663045350545434794101057114638111010748384539204967571321988112630659150331484123590589785822598727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0be41c41b3bf3ca4
  have hBridge24 : q11EdgeS000G008082P06AtanShifted.hi = N3.frac (1641287895654605187220606630359038411458855705892089345304103238084901610774996242312020330615386852850145194929984157088834876729952110013628012936831198161337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d96139b29c47bff7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1641287895654605187220606630359038411458855705892089345304103238084901610774996242312020330615386852850145194929984157088834876729952110013628012936831198161337 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4600969513453814222358946779040657846684904360144095399443307670052447518155837649508384620123637846791740249634652402995189098769552007803389824583542828341305760038958499307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082P06AtanShifted.hi) = N3.frac (4600969513453814222358946779040657846684904360144095399443307670052447518155837649508384620123637846791740249634652402995189098769552007803389824583542828341305760038958499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1641287895513986023771622242965279452645780964835016732487180663045350545434794101057114638111010748384539204967571321988112630659150331484123590589785822598727 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4600969513456496320065208345467797457840251689184501168915366478527502050125969259569122948566111156244469622374375625464005913705949081866790280482221864789096926206426249749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082P06AtanShifted.lo) = N3.frac (4600969513456496320065208345467797457840251689184501168915366478527502050125969259569122948566111156244469622374375625464005913705949081866790280482221864789096926206426249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G008082P06AtanPositive.lo = N3.frac (4600969513453814222358946779040657846684904360144095399443307670052447518155837649508384620123637846791740249634652402995189098769552007803389824583542828341305760038958499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_daaeb08ba329fe80
  have hBridge46 : q11EdgeS000G008082P06AtanPositive.hi = N3.frac (4600969513456496320065208345467797457840251689184501168915366478527502050125969259569122948566111156244469622374375625464005913705949081866790280482221864789096926206426249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68739ae2c7d5bdc3
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4600969513453814222358946779040657846684904360144095399443307670052447518155837649508384620123637846791740249634652402995189098769552007803389824583542828341305760038958499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4600969513453814222358946779040657846684904360144095399443307670052447518155837649508384620123637846791740249634652402995189098769552007803389824583542828341305760038958499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082P06AtanShifted.hi) = q11EdgeS000G008082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4600969513456496320065208345467797457840251689184501168915366478527502050125969259569122948566111156244469622374375625464005913705949081866790280482221864789096926206426249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4600969513456496320065208345467797457840251689184501168915366478527502050125969259569122948566111156244469622374375625464005913705949081866790280482221864789096926206426249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082P06AtanShifted.lo) = q11EdgeS000G008082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G008082P06AtanValue_exact : atanI q11EdgeS000G008082P06AtanArgument = q11EdgeS000G008082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G008082P06AtanArgument q11EdgeS000G008082P06AtanMagnitude q11EdgeS000G008082P06AtanPositive q11EdgeS000G008082P06AtanValue
    q11EdgeS000G008082P06AtanMagnitude_exact q11EdgeS000G008082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P06AtanArgument = N3.frac (7031755559359821375129) (74648400950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt7 : (0 : Int) * 74648400950000000000 ≤ (7031755559359821375129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7031755559359821375129 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G008082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082P06AtanPositive.lo = N3.frac (4600969513453814222358946779040657846684904360144095399443307670052447518155837649508384620123637846791740249634652402995189098769552007803389824583542828341305760038958499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_daaeb08ba329fe80
  have hBridge10 : q11EdgeS000G008082P06AtanPositive.hi = N3.frac (4600969513456496320065208345467797457840251689184501168915366478527502050125969259569122948566111156244469622374375625464005913705949081866790280482221864789096926206426249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68739ae2c7d5bdc3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1715436961154 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4600969513453814222358946779040657846684904360144095399443307670052447518155837649508384620123637846791740249634652402995189098769552007803389824583542828341305760038958499307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 520415229062417187632557850332906508566789126366307744530298476150774281033371301502230637346044837957885771292833747071233498711741573314040599852538804160112748749737951232 rfl
  have hInt13 : (4600969513453814222358946779040657846684904360144095399443307670052447518155837649508384620123637846791740249634652402995189098769552007803389824583542828341305760038958499307 : Int) * 1099511627776 < ((1715436961154 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2428582369591217023062324747539077567665183692913889324315198717367032656147600004992107388830362217219348042437685120900970327710446577287703070652730034239887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G008082P06AtanPositive.lo) = N3.frac (1715436961154) 1099511627776 := root129_rdn_cert (1715436961154 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1715436961156 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4600969513456496320065208345467797457840251689184501168915366478527502050125969259569122948566111156244469622374375625464005913705949081866790280482221864789096926206426249749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 520415245274713786869501617484552192205239974851299332091034019478206134686497729185039862973878129841173069959268470576726484422619313609385222225367918265878453218101428223 rfl
  have hInt17 : (4600969513456496320065208345467797457840251689184501168915366478527502050125969259569122948566111156244469622374375625464005913705949081866790280482221864789096926206426249749 : Int) * 1099511627776 ≤ (1715436961156 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2428582353378920423825380980387431884026732844428897736754463174039600802494473577309298163202528925336060743771250397395477341999568836992358448279900920134121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G008082P06AtanPositive.hi) = N3.frac (1715436961156) 1099511627776 := root129_rup_cert (1715436961156 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G008082P06AtanValue.lo = N3.frac (857718480577) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G008082P06AtanValue.hi = N3.frac (428859240289) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715436961154 : Int) * 549755813888 = (857718480577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G008082P06AtanPositive.lo) = q11EdgeS000G008082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715436961156 : Int) * 274877906944 = (428859240289 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G008082P06AtanPositive.hi) = q11EdgeS000G008082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G008082P06 : EV := ⟨⟨((-993339095061 : Rat) / 1099511627776), ((-993339095059 : Rat) / 1099511627776)⟩, ⟨((374947020415 : Rat) / 1099511627776), ((2929273597 : Rat) / 8589934592)⟩, ⟨((857718480577 : Rat) / 549755813888), ((428859240289 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G008082P06AtU_exact : edge q11EdgeS000G008082P06U q11EdgeS000G008082Y = q11EdgeS000G008082P06 := by
  refine q11Edge082_exact q11EdgeS000G008082P06U q11EdgeS000G008082Y q11EdgeS000G008082P06LogArgument q11EdgeS000G008082P06AtanArgument q11EdgeS000G008082P06LogValue q11EdgeS000G008082P06AtanValue q11EdgeS000G008082P06
    q11EdgeS000G008082P06LogArgument_exact q11EdgeS000G008082P06AtanArgument_exact q11EdgeS000G008082P06LogValue_exact q11EdgeS000G008082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P06U = N3.frac (7031755559359821375129) (5000212520118395605000) := rfl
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
  have hInt18 : (0 : Int) * 5000212520118395605000 ≤ (7031755559359821375129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7031755559359821375129 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G008082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000042504023679121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000042504023679120 rfl
  have hInt22 : (0 : Int) * 1000042504023679121 ≤ (14929680190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14929680190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G008082P06LogValue.lo = N3.frac (374947020415) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G008082P06LogValue.hi = N3.frac (2929273597) (4294967296) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (374947020415 : Int) * (1099511627776 : Int) = (374947020415 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P06LogValue.lo) = N3.frac (374947020415) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2929273597 : Int) * (8589934592 : Int) = (2929273597 : Int) * 2 * 4294967296 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P06LogValue.hi) = N3.frac (2929273597) (8589934592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G008082P06AtanValue.lo = N3.frac (857718480577) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G008082P06AtanValue.hi = N3.frac (428859240289) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((374947020415 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-724564607361 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P06LogValue.lo) - (1 : Rat)) = N3.frac (-724564607361) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7031755559359821375129 : Int) * (-724564607361 : Int) * (5497791807221312299895074324480000 : Int) = (-5094961205926077903189438975724569 : Int) * 5000212520118395605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P06LogValue.lo) - (1 : Rat))) = N3.frac (-5094961205926077903189438975724569) (5497791807221312299895074324480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295149849391650234293026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14929680190000000 : Int) * (857718480577 : Int) * (4295149849391650234293026816 : Int) = (100042676625526067731484375 : Int) * 1000042504023679121 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G008082Y * q11EdgeS000G008082P06AtanValue.lo) = N3.frac (100042676625526067731484375) (4295149849391650234293026816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295149849391650234293026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5094961205926077903189438975724569 : Int) * 4295149849391650234293026816 + (100042676625526067731484375 : Int) * 5497791807221312299895074324480000) * (5497791807221312299895074324480000 : Int) = (-4966906579845404536493138975724569 : Int) * 5497791807221312299895074324480000 * 4295149849391650234293026816 := rfl
  have hBridge57 : ((q11EdgeS000G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P06AtanValue.lo)) = N3.frac (-4966906579845404536493138975724569) (5497791807221312299895074324480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2929273597 : Int) * 1 - (1 : Int) * 8589934592) * (8589934592 : Int) = (-5660660995 : Int) * 8589934592 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P06LogValue.hi) - (1 : Rat)) = N3.frac (-5660660995) (8589934592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8590299698783300468586053632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7031755559359821375129 : Int) * (-5660660995 : Int) * (8590299698783300468586053632000 : Int) = (-7960876884248509605671998678671 : Int) * 5000212520118395605000 * 8589934592 := rfl
  have hBridge67 : (q11EdgeS000G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P06LogValue.hi) - (1 : Rat))) = N3.frac (-7960876884248509605671998678671) (8590299698783300468586053632000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147574924695825117146513408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14929680190000000 : Int) * (428859240289 : Int) * (2147574924695825117146513408 : Int) = (50021338312821352928984375 : Int) * 1000042504023679121 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G008082Y * q11EdgeS000G008082P06AtanValue.hi) = N3.frac (50021338312821352928984375) (2147574924695825117146513408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8590299698783300468586053632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147574924695825117146513408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8590299698783300468586053632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7960876884248509605671998678671 : Int) * 2147574924695825117146513408 + (50021338312821352928984375 : Int) * 8590299698783300468586053632000) * (8590299698783300468586053632000 : Int) = (-7760791530997224193956061178671 : Int) * 8590299698783300468586053632000 * 2147574924695825117146513408 := rfl
  have hBridge77 : ((q11EdgeS000G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P06AtanValue.hi)) = N3.frac (-7760791530997224193956061178671) (8590299698783300468586053632000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497791807221312299895074324480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-993339095061 : Int) * 5497791807221312299895074324480000 ≤ (-4966906579845404536493138975724569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1852468577855744875588869167251456 rfl
  have hInt80 : (-4966906579845404536493138975724569 : Int) * 1099511627776 < ((-993339095061 : Int)+1) * 5497791807221312299895074324480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3645323229365567424306205157228543 rfl
  have hBridge81 : (rdn ((q11EdgeS000G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P06AtanValue.lo))) = N3.frac (-993339095061) 1099511627776 := root129_rdn_cert (-993339095061 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8590299698783300468586053632000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-993339095059 : Int)-1) * 8590299698783300468586053632000 < (-7760791530997224193956061178671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6641136471106104965513875554303 rfl
  have hInt84 : (-7760791530997224193956061178671 : Int) * 1099511627776 ≤ (-993339095059 : Int) * 8590299698783300468586053632000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1949163227677195503072178077696 rfl
  have hBridge85 : (rup ((q11EdgeS000G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P06AtanValue.hi))) = N3.frac (-993339095059) 1099511627776 := root129_rup_cert (-993339095059 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G008082P06.g.lo = N3.frac (-993339095061) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-993339095061 : Int) * 1099511627776 = (-993339095061 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P06AtanValue.lo))) = q11EdgeS000G008082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G008082P06.g.hi = N3.frac (-993339095059) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-993339095059 : Int) * 1099511627776 = (-993339095059 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P06AtanValue.hi))) = q11EdgeS000G008082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G008082P06.l.lo = N3.frac (374947020415) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (374947020415 : Int) * 1099511627776 = (374947020415 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P06LogValue.lo) = q11EdgeS000G008082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G008082P06.l.hi = N3.frac (2929273597) (8589934592) := rfl
  have hInt102 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2929273597 : Int) * 8589934592 = (2929273597 : Int) * 8589934592 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P06LogValue.hi) = q11EdgeS000G008082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G008082P06.a.lo = N3.frac (857718480577) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (857718480577 : Int) * 549755813888 = (857718480577 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G008082P06AtanValue.lo = q11EdgeS000G008082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G008082P06.a.hi = N3.frac (428859240289) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (428859240289 : Int) * 274877906944 = (428859240289 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G008082P06AtanValue.hi = q11EdgeS000G008082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G008082P06_exact : edge (q11EdgeS000G008082X - pinnedEdge 6) q11EdgeS000G008082Y = q11EdgeS000G008082P06 := by
  rw [q11EdgeS000G008082P06U_exact]
  exact q11EdgeS000G008082P06AtU_exact

end Li2Lean.P0.Q11Data
end
