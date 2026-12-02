/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G002.Coordinates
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
def q11EdgeS000G002082P04U : Rat := ((2070495862768703985379 : Rat) / 1250004595902350605000)
def q11EdgeS000G002082P04LogArgument : Rat := ((4286983244456715895851786820533557845773641 : Rat) / 1562511489776998830916296564343866025000000)
def q11EdgeS000G002082P04AtanArgument : Rat := ((2070495862768703985379 : Rat) / 5488780775000000000)
theorem q11EdgeS000G002082P04U_exact : q11EdgeS000G002082X - pinnedEdge 4 = q11EdgeS000G002082P04U := by
  have hBridge1 : q11EdgeS000G002082X = N3.frac (3007999309695466939129) (1250004595902350605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999309695466939129 : Int) * 32 - (24 : Int) * 1250004595902350605000) * (1250004595902350605000 : Int) = (2070495862768703985379 : Int) * 1250004595902350605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G002082X - pinnedEdge 4) = N3.frac (2070495862768703985379) (1250004595902350605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G002082P04U = N3.frac (2070495862768703985379) (1250004595902350605000) := rfl
  have hInt9 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2070495862768703985379 : Int) * 1250004595902350605000 = (2070495862768703985379 : Int) * 1250004595902350605000 := rfl
  have hBridge12 : (q11EdgeS000G002082X - pinnedEdge 4) = q11EdgeS000G002082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G002082P04LogArgument_exact : q11EdgeS000G002082P04U ^ 2 + q11EdgeS000G002082Y ^ 2 = q11EdgeS000G002082P04LogArgument := by
  have hBridge1 : q11EdgeS000G002082P04U = N3.frac (2070495862768703985379) (1250004595902350605000) := rfl
  have hInt2 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2070495862768703985379 : Int) * (2070495862768703985379 : Int) * (1562511489776998830916296564343866025000000 : Int) = (4286953117742319886251161820533557845773641 : Int) * 1250004595902350605000 * 1250004595902350605000 := rfl
  have hBridge6 : (q11EdgeS000G002082P04U * q11EdgeS000G002082P04U) = N3.frac (4286953117742319886251161820533557845773641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P04U ^ 2) = (q11EdgeS000G002082P04U * q11EdgeS000G002082P04U) := pow_two q11EdgeS000G002082P04U
  have hBridge8 : (q11EdgeS000G002082P04U ^ 2) = N3.frac (4286953117742319886251161820533557845773641) (1562511489776998830916296564343866025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt10 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1097756155000000 : Int) * (1097756155000000 : Int) * (62500459591079953236651862573754641 : Int) = (1205068575840384025000000000000 : Int) * 250000919180470121 * 250000919180470121 := rfl
  have hBridge14 : (q11EdgeS000G002082Y * q11EdgeS000G002082Y) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G002082Y ^ 2) = (q11EdgeS000G002082Y * q11EdgeS000G002082Y) := pow_two q11EdgeS000G002082Y
  have hBridge16 : (q11EdgeS000G002082Y ^ 2) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := hBridge15.trans hBridge14
  have hInt17 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4286953117742319886251161820533557845773641 : Int) * 62500459591079953236651862573754641 + (1205068575840384025000000000000 : Int) * 1562511489776998830916296564343866025000000) * (1562511489776998830916296564343866025000000 : Int) = (4286983244456715895851786820533557845773641 : Int) * 1562511489776998830916296564343866025000000 * 62500459591079953236651862573754641 := rfl
  have hBridge21 : ((q11EdgeS000G002082P04U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = N3.frac (4286983244456715895851786820533557845773641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G002082P04LogArgument = N3.frac (4286983244456715895851786820533557845773641) (1562511489776998830916296564343866025000000) := rfl
  have hInt23 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4286983244456715895851786820533557845773641 : Int) * 1562511489776998830916296564343866025000000 = (4286983244456715895851786820533557845773641 : Int) * 1562511489776998830916296564343866025000000 := rfl
  have hBridge26 : ((q11EdgeS000G002082P04U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = q11EdgeS000G002082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G002082P04AtanArgument_exact : q11EdgeS000G002082P04U / q11EdgeS000G002082Y = q11EdgeS000G002082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G002082P04U = N3.frac (2070495862768703985379) (1250004595902350605000) := rfl
  have hBridge2 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097756155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2070495862768703985379 : Int) * 250000919180470121 * (5488780775000000000 : Int) = (2070495862768703985379 : Int) * 1250004595902350605000 * (1097756155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G002082P04U / q11EdgeS000G002082Y) = N3.frac (2070495862768703985379) (5488780775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G002082P04AtanArgument = N3.frac (2070495862768703985379) (5488780775000000000) := rfl
  have hInt10 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2070495862768703985379 : Int) * 5488780775000000000 = (2070495862768703985379 : Int) * 5488780775000000000 := rfl
  have hBridge13 : (q11EdgeS000G002082P04U / q11EdgeS000G002082Y) = q11EdgeS000G002082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G002082P04LogK : Int := 2
def q11EdgeS000G002082P04LogDown : Rat := ((754168522311 : Rat) / 1099511627776)
def q11EdgeS000G002082P04LogUp : Rat := ((94271065289 : Rat) / 137438953472)
def q11EdgeS000G002082P04LogY : Rat := ((-345343105465 : Rat) / 1853680150087)
theorem q11EdgeS000G002082P04LogK_exact : logRed q11EdgeS000G002082P04LogArgument = q11EdgeS000G002082P04LogK := by
  have hBridge1 : q11EdgeS000G002082P04LogArgument = N3.frac (4286983244456715895851786820533557845773641) (1562511489776998830916296564343866025000000) := rfl
  have hInt2 : (1562511489776998830916296564343866025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-769784289380638555586033973659869547708039 : Int) * 4286983244456715895851786820533557845773641 + (2112017973635380962479376062945196496986014 : Int) * 1562511489776998830916296564343866025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G002082P04LogArgument.num = (4286983244456715895851786820533557845773641 : Int) ∧ q11EdgeS000G002082P04LogArgument.den = (1562511489776998830916296564343866025000000 : Nat) := N3.canonical hInt2 (-769784289380638555586033973659869547708039) (2112017973635380962479376062945196496986014) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4286983244456715895851786820533557845773641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4286983244456715895851786820533557845773641 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4286983244456715895851786820533557845773641 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562511489776998830916296564343866025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562511489776998830916296564343866025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562511489776998830916296564343866025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3125022979553997661832593128687732050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4286983244456715895851786820533557845773641 : Int) * 1 * (3125022979553997661832593128687732050000000 : Int) = (4286983244456715895851786820533557845773641 : Int) * 1562511489776998830916296564343866025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G002082P04LogArgument / pow2z (1 : Int)) = N3.frac (4286983244456715895851786820533557845773641) (3125022979553997661832593128687732050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3125022979553997661832593128687732050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125022979553997661832593128687732049999999 rfl
  have hInt41 : (4 : Int) * 3125022979553997661832593128687732050000000 < (4286983244456715895851786820533557845773641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360857815154157040224987946849745337320922 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G002082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G002082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G002082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4286983244456715895851786820533557845773641 : Int) - (Nat.log2 1562511489776998830916296564343866025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G002082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G002082P04LogDown_exact : rdn (q11EdgeS000G002082P04LogArgument / pow2z q11EdgeS000G002082P04LogK) = q11EdgeS000G002082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G002082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G002082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P04LogArgument = N3.frac (4286983244456715895851786820533557845773641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250045959107995323665186257375464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4286983244456715895851786820533557845773641 : Int) * 1 * (6250045959107995323665186257375464100000000 : Int) = (4286983244456715895851786820533557845773641 : Int) * 1562511489776998830916296564343866025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P04LogArgument / pow2z q11EdgeS000G002082P04LogK) = N3.frac (4286983244456715895851786820533557845773641) (6250045959107995323665186257375464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250045959107995323665186257375464100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (754168522311 : Int) * 6250045959107995323665186257375464100000000 ≤ (4286983244456715895851786820533557845773641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4727858509100524843557482434402442844252416 rfl
  have hInt18 : (4286983244456715895851786820533557845773641 : Int) * 1099511627776 < ((754168522311 : Int)+1) * 6250045959107995323665186257375464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1522187450007470480107703822973021255747583 rfl
  have hBridge19 : (rdn (q11EdgeS000G002082P04LogArgument / pow2z q11EdgeS000G002082P04LogK)) = N3.frac (754168522311) 1099511627776 := root129_rdn_cert (754168522311 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082P04LogDown = N3.frac (754168522311) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754168522311 : Int) * 1099511627776 = (754168522311 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G002082P04LogArgument / pow2z q11EdgeS000G002082P04LogK)) = q11EdgeS000G002082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082P04LogUp_exact : rup (q11EdgeS000G002082P04LogArgument / pow2z q11EdgeS000G002082P04LogK) = q11EdgeS000G002082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G002082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G002082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P04LogArgument = N3.frac (4286983244456715895851786820533557845773641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250045959107995323665186257375464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4286983244456715895851786820533557845773641 : Int) * 1 * (6250045959107995323665186257375464100000000 : Int) = (4286983244456715895851786820533557845773641 : Int) * 1562511489776998830916296564343866025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P04LogArgument / pow2z q11EdgeS000G002082P04LogK) = N3.frac (4286983244456715895851786820533557845773641) (6250045959107995323665186257375464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250045959107995323665186257375464100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((754168522312 : Int)-1) * 6250045959107995323665186257375464100000000 < (4286983244456715895851786820533557845773641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4727858509100524843557482434402442844252415 rfl
  have hInt18 : (4286983244456715895851786820533557845773641 : Int) * 1099511627776 ≤ (754168522312 : Int) * 6250045959107995323665186257375464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1522187450007470480107703822973021255747584 rfl
  have hBridge19 : (rup (q11EdgeS000G002082P04LogArgument / pow2z q11EdgeS000G002082P04LogK)) = N3.frac (754168522312) 1099511627776 := root129_rup_cert (754168522312 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082P04LogUp = N3.frac (94271065289) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754168522312 : Int) * 137438953472 = (94271065289 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G002082P04LogArgument / pow2z q11EdgeS000G002082P04LogK)) = q11EdgeS000G002082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082P04LogY_exact : logCoordinate q11EdgeS000G002082P04LogDown = q11EdgeS000G002082P04LogY := by
  have hBridge1 : q11EdgeS000G002082P04LogDown = N3.frac (754168522311) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((754168522311 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-345343105465 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G002082P04LogDown - (1 : Rat)) = N3.frac (-345343105465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((754168522311 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1853680150087 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G002082P04LogDown + (1 : Rat)) = N3.frac (1853680150087) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-345343105465 : Int) * 1099511627776 * (1853680150087 : Int) = (-345343105465 : Int) * 1099511627776 * (1853680150087 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G002082P04LogDown - (1 : Rat)) / (q11EdgeS000G002082P04LogDown + (1 : Rat))) = N3.frac (-345343105465) (1853680150087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G002082P04LogDown = ((q11EdgeS000G002082P04LogDown - (1 : Rat)) / (q11EdgeS000G002082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G002082P04LogDown = N3.frac (-345343105465) (1853680150087) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G002082P04LogY = N3.frac (-345343105465) (1853680150087) := rfl
  have hInt23 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-345343105465 : Int) * 1853680150087 = (-345343105465 : Int) * 1853680150087 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G002082P04LogDown = q11EdgeS000G002082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G002082P04LogH0 : Rat := ((335879092974913658555902726487822084215502076687484707386824443351620356212994845721978675509494362071291184721133492343206332 : Rat) / 331956539259200450650082130371782420808848209280369045664672409403992138494876849649997299485418340189182454555299187109712357)
def q11EdgeS000G002082P04LogH1 : Rat := ((32890260972990768717720942463879175616198833699432709455839871762982034954092433870732110517995088391 : Rat) / 96607674829472692447280739150157695816687526668753680043968232717841985014787832027150263177500724853)
def q11EdgeS000G002082P04LogH2 : Rat := ((28831627045797690679494353623963899358809408646091700516446694195238930038112 : Rat) / 140576276291843806435938184041129676280325248774478675352923657210654715996185)
def q11EdgeS000G002082P04LogH3 : Rat := ((1201342632879219605839241282326655075744655357866639 : Rat) / 8182244108850858274176143195331155373947003129204373)
def q11EdgeS000G002082P04LogH4 : Rat := ((38870787831522082322979284 : Rat) / 340176879783829721764649331)
def q11EdgeS000G002082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082P04LogP1 : Rat := ((119261860492210112866225 : Rat) / 3436130098826562846107569)
def q11EdgeS000G002082P04LogP2 : Rat := ((14223391368063387384742644564781953284745750625 : Rat) / 11806990056061844551480726111588968793574319089761)
def q11EdgeS000G002082P04LogP3 : Rat := ((1696308117064081248019913727659058152928101616625383790734207835140625 : Rat) / 40570353908180030717442477356747381321883188679503225210078977549972501009)
def q11EdgeS000G002082P04LogP4 : Rat := ((202304862009100078585981269168968014353822125076471867283518432587036373957083748994687890625 : Rat) / 139405014183943279144705251298928853992334093317104877408323568135414119790458632073809903575037121)
def q11EdgeS000G002082P04LogP5 : Rat := ((24127254229825111261195519880099137373045042901174391175513352269451156541172745722075266272444147022498518056640625 : Rat) / 479013765164791415079483593610075643302811268802841335735458022227982883830991125036071139228597893490883772807069534068849)
def q11EdgeS000G002082P04LogP6 : Rat := ((2877461228017488771331446074083365203815777865802615694357103145590991882302489745387237173734505067510838757214939636119383178613525390625 : Rat) / 1645953616234978692305937321050258117082838437431706290656117928718919530570526427198998675313906421991681276171276386304358132674127452094506018081)
theorem q11EdgeS000G002082P04LogH6_exact : hsum (q11EdgeS000G002082P04LogY ^ 2) 6 0 = q11EdgeS000G002082P04LogH6 := by
  have hBridge1 : q11EdgeS000G002082P04LogY = N3.frac (-345343105465) (1853680150087) := rfl
  have hInt2 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345343105465 : Int) * (-345343105465 : Int) * (3436130098826562846107569 : Int) = (119261860492210112866225 : Int) * 1853680150087 * 1853680150087 := rfl
  have hBridge6 : (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) = N3.frac (119261860492210112866225) (3436130098826562846107569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P04LogY ^ 2) = (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) := pow_two q11EdgeS000G002082P04LogY
  have hBridge8 : (q11EdgeS000G002082P04LogY ^ 2) = N3.frac (119261860492210112866225) (3436130098826562846107569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G002082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G002082P04LogH5_exact : hsum (q11EdgeS000G002082P04LogY ^ 2) 5 1 = q11EdgeS000G002082P04LogH5 := by
  have hBridge1 : q11EdgeS000G002082P04LogY = N3.frac (-345343105465) (1853680150087) := rfl
  have hInt2 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345343105465 : Int) * (-345343105465 : Int) * (3436130098826562846107569 : Int) = (119261860492210112866225 : Int) * 1853680150087 * 1853680150087 := rfl
  have hBridge6 : (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) = N3.frac (119261860492210112866225) (3436130098826562846107569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P04LogY ^ 2) = (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) := pow_two q11EdgeS000G002082P04LogY
  have hBridge8 : (q11EdgeS000G002082P04LogY ^ 2) = N3.frac (119261860492210112866225) (3436130098826562846107569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119261860492210112866225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3436130098826562846107569 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G002082P04LogY ^ 2) * q11EdgeS000G002082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082P04LogY ^ 2) * q11EdgeS000G002082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082P04LogY ^ 2) * q11EdgeS000G002082P04LogH6)) = q11EdgeS000G002082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P04LogY ^ 2) 5 0 q11EdgeS000G002082P04LogH6 q11EdgeS000G002082P04LogH5 q11EdgeS000G002082P04LogH6_exact hBridge32
theorem q11EdgeS000G002082P04LogH4_exact : hsum (q11EdgeS000G002082P04LogY ^ 2) 4 2 = q11EdgeS000G002082P04LogH4 := by
  have hBridge1 : q11EdgeS000G002082P04LogY = N3.frac (-345343105465) (1853680150087) := rfl
  have hInt2 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345343105465 : Int) * (-345343105465 : Int) * (3436130098826562846107569 : Int) = (119261860492210112866225 : Int) * 1853680150087 * 1853680150087 := rfl
  have hBridge6 : (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) = N3.frac (119261860492210112866225) (3436130098826562846107569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P04LogY ^ 2) = (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) := pow_two q11EdgeS000G002082P04LogY
  have hBridge8 : (q11EdgeS000G002082P04LogY ^ 2) = N3.frac (119261860492210112866225) (3436130098826562846107569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P04LogH4 = N3.frac (38870787831522082322979284) (340176879783829721764649331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37797431087092191307183259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119261860492210112866225 : Int) * (1 : Int) * (37797431087092191307183259 : Int) = (119261860492210112866225 : Int) * 3436130098826562846107569 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G002082P04LogY ^ 2) * q11EdgeS000G002082P04LogH5) = N3.frac (119261860492210112866225) (37797431087092191307183259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37797431087092191307183259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (340176879783829721764649331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37797431087092191307183259 + (119261860492210112866225 : Int) * 9) * (340176879783829721764649331 : Int) = (38870787831522082322979284 : Int) * 9 * 37797431087092191307183259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082P04LogY ^ 2) * q11EdgeS000G002082P04LogH5)) = N3.frac (38870787831522082322979284) (340176879783829721764649331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (340176879783829721764649331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (340176879783829721764649331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38870787831522082322979284 : Int) * 340176879783829721764649331 = (38870787831522082322979284 : Int) * 340176879783829721764649331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082P04LogY ^ 2) * q11EdgeS000G002082P04LogH5)) = q11EdgeS000G002082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P04LogY ^ 2) 4 1 q11EdgeS000G002082P04LogH5 q11EdgeS000G002082P04LogH4 q11EdgeS000G002082P04LogH5_exact hBridge32
theorem q11EdgeS000G002082P04LogH3_exact : hsum (q11EdgeS000G002082P04LogY ^ 2) 3 3 = q11EdgeS000G002082P04LogH3 := by
  have hBridge1 : q11EdgeS000G002082P04LogY = N3.frac (-345343105465) (1853680150087) := rfl
  have hInt2 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345343105465 : Int) * (-345343105465 : Int) * (3436130098826562846107569 : Int) = (119261860492210112866225 : Int) * 1853680150087 * 1853680150087 := rfl
  have hBridge6 : (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) = N3.frac (119261860492210112866225) (3436130098826562846107569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P04LogY ^ 2) = (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) := pow_two q11EdgeS000G002082P04LogY
  have hBridge8 : (q11EdgeS000G002082P04LogY ^ 2) = N3.frac (119261860492210112866225) (3436130098826562846107569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P04LogH3 = N3.frac (1201342632879219605839241282326655075744655357866639) (8182244108850858274176143195331155373947003129204373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P04LogH4 = N3.frac (38870787831522082322979284) (340176879783829721764649331) := rfl
  have hInt19 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (340176879783829721764649331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1168892015550122610596591885047307910563857589886339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119261860492210112866225 : Int) * (38870787831522082322979284 : Int) * (1168892015550122610596591885047307910563857589886339 : Int) = (4635802475585285034664199611335309311542538282900 : Int) * 3436130098826562846107569 * 340176879783829721764649331 := rfl
  have hBridge23 : ((q11EdgeS000G002082P04LogY ^ 2) * q11EdgeS000G002082P04LogH4) = N3.frac (4635802475585285034664199611335309311542538282900) (1168892015550122610596591885047307910563857589886339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1168892015550122610596591885047307910563857589886339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8182244108850858274176143195331155373947003129204373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1168892015550122610596591885047307910563857589886339 + (4635802475585285034664199611335309311542538282900 : Int) * 7) * (8182244108850858274176143195331155373947003129204373 : Int) = (1201342632879219605839241282326655075744655357866639 : Int) * 7 * 1168892015550122610596591885047307910563857589886339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082P04LogY ^ 2) * q11EdgeS000G002082P04LogH4)) = N3.frac (1201342632879219605839241282326655075744655357866639) (8182244108850858274176143195331155373947003129204373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8182244108850858274176143195331155373947003129204373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8182244108850858274176143195331155373947003129204373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1201342632879219605839241282326655075744655357866639 : Int) * 8182244108850858274176143195331155373947003129204373 = (1201342632879219605839241282326655075744655357866639 : Int) * 8182244108850858274176143195331155373947003129204373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082P04LogY ^ 2) * q11EdgeS000G002082P04LogH4)) = q11EdgeS000G002082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P04LogY ^ 2) 3 2 q11EdgeS000G002082P04LogH4 q11EdgeS000G002082P04LogH3 q11EdgeS000G002082P04LogH4_exact hBridge32
theorem q11EdgeS000G002082P04LogH2_exact : hsum (q11EdgeS000G002082P04LogY ^ 2) 2 4 = q11EdgeS000G002082P04LogH2 := by
  have hBridge1 : q11EdgeS000G002082P04LogY = N3.frac (-345343105465) (1853680150087) := rfl
  have hInt2 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345343105465 : Int) * (-345343105465 : Int) * (3436130098826562846107569 : Int) = (119261860492210112866225 : Int) * 1853680150087 * 1853680150087 := rfl
  have hBridge6 : (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) = N3.frac (119261860492210112866225) (3436130098826562846107569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P04LogY ^ 2) = (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) := pow_two q11EdgeS000G002082P04LogY
  have hBridge8 : (q11EdgeS000G002082P04LogY ^ 2) = N3.frac (119261860492210112866225) (3436130098826562846107569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P04LogH2 = N3.frac (28831627045797690679494353623963899358809408646091700516446694195238930038112) (140576276291843806435938184041129676280325248774478675352923657210654715996185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P04LogH3 = N3.frac (1201342632879219605839241282326655075744655357866639) (8182244108850858274176143195331155373947003129204373) := rfl
  have hInt19 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8182244108850858274176143195331155373947003129204373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28115255258368761287187636808225935256065049754895735070584731442130943199237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119261860492210112866225 : Int) * (1201342632879219605839241282326655075744655357866639 : Int) * (28115255258368761287187636808225935256065049754895735070584731442130943199237 : Int) = (143274357485785878461343363147592820548871778239193089172392550621597367775 : Int) * 3436130098826562846107569 * 8182244108850858274176143195331155373947003129204373 := rfl
  have hBridge23 : ((q11EdgeS000G002082P04LogY ^ 2) * q11EdgeS000G002082P04LogH3) = N3.frac (143274357485785878461343363147592820548871778239193089172392550621597367775) (28115255258368761287187636808225935256065049754895735070584731442130943199237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28115255258368761287187636808225935256065049754895735070584731442130943199237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140576276291843806435938184041129676280325248774478675352923657210654715996185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28115255258368761287187636808225935256065049754895735070584731442130943199237 + (143274357485785878461343363147592820548871778239193089172392550621597367775 : Int) * 5) * (140576276291843806435938184041129676280325248774478675352923657210654715996185 : Int) = (28831627045797690679494353623963899358809408646091700516446694195238930038112 : Int) * 5 * 28115255258368761287187636808225935256065049754895735070584731442130943199237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082P04LogY ^ 2) * q11EdgeS000G002082P04LogH3)) = N3.frac (28831627045797690679494353623963899358809408646091700516446694195238930038112) (140576276291843806435938184041129676280325248774478675352923657210654715996185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140576276291843806435938184041129676280325248774478675352923657210654715996185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140576276291843806435938184041129676280325248774478675352923657210654715996185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28831627045797690679494353623963899358809408646091700516446694195238930038112 : Int) * 140576276291843806435938184041129676280325248774478675352923657210654715996185 = (28831627045797690679494353623963899358809408646091700516446694195238930038112 : Int) * 140576276291843806435938184041129676280325248774478675352923657210654715996185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082P04LogY ^ 2) * q11EdgeS000G002082P04LogH3)) = q11EdgeS000G002082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P04LogY ^ 2) 2 3 q11EdgeS000G002082P04LogH3 q11EdgeS000G002082P04LogH2 q11EdgeS000G002082P04LogH3_exact hBridge32
theorem q11EdgeS000G002082P04LogH1_exact : hsum (q11EdgeS000G002082P04LogY ^ 2) 1 5 = q11EdgeS000G002082P04LogH1 := by
  have hBridge1 : q11EdgeS000G002082P04LogY = N3.frac (-345343105465) (1853680150087) := rfl
  have hInt2 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345343105465 : Int) * (-345343105465 : Int) * (3436130098826562846107569 : Int) = (119261860492210112866225 : Int) * 1853680150087 * 1853680150087 := rfl
  have hBridge6 : (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) = N3.frac (119261860492210112866225) (3436130098826562846107569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P04LogY ^ 2) = (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) := pow_two q11EdgeS000G002082P04LogY
  have hBridge8 : (q11EdgeS000G002082P04LogY ^ 2) = N3.frac (119261860492210112866225) (3436130098826562846107569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P04LogH1 = N3.frac (32890260972990768717720942463879175616198833699432709455839871762982034954092433870732110517995088391) (96607674829472692447280739150157695816687526668753680043968232717841985014787832027150263177500724853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P04LogH2 = N3.frac (28831627045797690679494353623963899358809408646091700516446694195238930038112) (140576276291843806435938184041129676280325248774478675352923657210654715996185) := rfl
  have hInt19 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140576276291843806435938184041129676280325248774478675352923657210654715996185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (96607674829472692447280739150157695816687526668753680043968232717841985014787832027150263177500724853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119261860492210112866225 : Int) * (28831627045797690679494353623963899358809408646091700516446694195238930038112 : Int) * (96607674829472692447280739150157695816687526668753680043968232717841985014787832027150263177500724853 : Int) = (687702696499871235294029413826610343969658143181482774517127523701373282496489861682022792161513440 : Int) * 3436130098826562846107569 * 140576276291843806435938184041129676280325248774478675352923657210654715996185 := rfl
  have hBridge23 : ((q11EdgeS000G002082P04LogY ^ 2) * q11EdgeS000G002082P04LogH2) = N3.frac (687702696499871235294029413826610343969658143181482774517127523701373282496489861682022792161513440) (96607674829472692447280739150157695816687526668753680043968232717841985014787832027150263177500724853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96607674829472692447280739150157695816687526668753680043968232717841985014787832027150263177500724853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96607674829472692447280739150157695816687526668753680043968232717841985014787832027150263177500724853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 96607674829472692447280739150157695816687526668753680043968232717841985014787832027150263177500724853 + (687702696499871235294029413826610343969658143181482774517127523701373282496489861682022792161513440 : Int) * 3) * (96607674829472692447280739150157695816687526668753680043968232717841985014787832027150263177500724853 : Int) = (32890260972990768717720942463879175616198833699432709455839871762982034954092433870732110517995088391 : Int) * 3 * 96607674829472692447280739150157695816687526668753680043968232717841985014787832027150263177500724853 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082P04LogY ^ 2) * q11EdgeS000G002082P04LogH2)) = N3.frac (32890260972990768717720942463879175616198833699432709455839871762982034954092433870732110517995088391) (96607674829472692447280739150157695816687526668753680043968232717841985014787832027150263177500724853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96607674829472692447280739150157695816687526668753680043968232717841985014787832027150263177500724853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96607674829472692447280739150157695816687526668753680043968232717841985014787832027150263177500724853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32890260972990768717720942463879175616198833699432709455839871762982034954092433870732110517995088391 : Int) * 96607674829472692447280739150157695816687526668753680043968232717841985014787832027150263177500724853 = (32890260972990768717720942463879175616198833699432709455839871762982034954092433870732110517995088391 : Int) * 96607674829472692447280739150157695816687526668753680043968232717841985014787832027150263177500724853 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082P04LogY ^ 2) * q11EdgeS000G002082P04LogH2)) = q11EdgeS000G002082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P04LogY ^ 2) 1 4 q11EdgeS000G002082P04LogH2 q11EdgeS000G002082P04LogH1 q11EdgeS000G002082P04LogH2_exact hBridge32
theorem q11EdgeS000G002082P04LogH0_exact : hsum (q11EdgeS000G002082P04LogY ^ 2) 0 6 = q11EdgeS000G002082P04LogH0 := by
  have hBridge1 : q11EdgeS000G002082P04LogY = N3.frac (-345343105465) (1853680150087) := rfl
  have hInt2 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345343105465 : Int) * (-345343105465 : Int) * (3436130098826562846107569 : Int) = (119261860492210112866225 : Int) * 1853680150087 * 1853680150087 := rfl
  have hBridge6 : (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) = N3.frac (119261860492210112866225) (3436130098826562846107569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P04LogY ^ 2) = (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) := pow_two q11EdgeS000G002082P04LogY
  have hBridge8 : (q11EdgeS000G002082P04LogY ^ 2) = N3.frac (119261860492210112866225) (3436130098826562846107569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P04LogH0 = N3.frac (335879092974913658555902726487822084215502076687484707386824443351620356212994845721978675509494362071291184721133492343206332) (331956539259200450650082130371782420808848209280369045664672409403992138494876849649997299485418340189182454555299187109712357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P04LogH1 = N3.frac (32890260972990768717720942463879175616198833699432709455839871762982034954092433870732110517995088391) (96607674829472692447280739150157695816687526668753680043968232717841985014787832027150263177500724853) := rfl
  have hInt19 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96607674829472692447280739150157695816687526668753680043968232717841985014787832027150263177500724853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (331956539259200450650082130371782420808848209280369045664672409403992138494876849649997299485418340189182454555299187109712357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119261860492210112866225 : Int) * (32890260972990768717720942463879175616198833699432709455839871762982034954092433870732110517995088391 : Int) * (331956539259200450650082130371782420808848209280369045664672409403992138494876849649997299485418340189182454555299187109712357 : Int) = (3922553715713207905820596116039663406653867407115661722152033947628217718117996071981376024076021882108730165834305233493975 : Int) * 3436130098826562846107569 * 96607674829472692447280739150157695816687526668753680043968232717841985014787832027150263177500724853 := rfl
  have hBridge23 : ((q11EdgeS000G002082P04LogY ^ 2) * q11EdgeS000G002082P04LogH1) = N3.frac (3922553715713207905820596116039663406653867407115661722152033947628217718117996071981376024076021882108730165834305233493975) (331956539259200450650082130371782420808848209280369045664672409403992138494876849649997299485418340189182454555299187109712357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (331956539259200450650082130371782420808848209280369045664672409403992138494876849649997299485418340189182454555299187109712357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (331956539259200450650082130371782420808848209280369045664672409403992138494876849649997299485418340189182454555299187109712357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 331956539259200450650082130371782420808848209280369045664672409403992138494876849649997299485418340189182454555299187109712357 + (3922553715713207905820596116039663406653867407115661722152033947628217718117996071981376024076021882108730165834305233493975 : Int) * 1) * (331956539259200450650082130371782420808848209280369045664672409403992138494876849649997299485418340189182454555299187109712357 : Int) = (335879092974913658555902726487822084215502076687484707386824443351620356212994845721978675509494362071291184721133492343206332 : Int) * 1 * 331956539259200450650082130371782420808848209280369045664672409403992138494876849649997299485418340189182454555299187109712357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082P04LogY ^ 2) * q11EdgeS000G002082P04LogH1)) = N3.frac (335879092974913658555902726487822084215502076687484707386824443351620356212994845721978675509494362071291184721133492343206332) (331956539259200450650082130371782420808848209280369045664672409403992138494876849649997299485418340189182454555299187109712357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (331956539259200450650082130371782420808848209280369045664672409403992138494876849649997299485418340189182454555299187109712357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (331956539259200450650082130371782420808848209280369045664672409403992138494876849649997299485418340189182454555299187109712357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (335879092974913658555902726487822084215502076687484707386824443351620356212994845721978675509494362071291184721133492343206332 : Int) * 331956539259200450650082130371782420808848209280369045664672409403992138494876849649997299485418340189182454555299187109712357 = (335879092974913658555902726487822084215502076687484707386824443351620356212994845721978675509494362071291184721133492343206332 : Int) * 331956539259200450650082130371782420808848209280369045664672409403992138494876849649997299485418340189182454555299187109712357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082P04LogY ^ 2) * q11EdgeS000G002082P04LogH1)) = q11EdgeS000G002082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P04LogY ^ 2) 0 5 q11EdgeS000G002082P04LogH1 q11EdgeS000G002082P04LogH0 q11EdgeS000G002082P04LogH1_exact hBridge32
theorem q11EdgeS000G002082P04LogP0_exact : (q11EdgeS000G002082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G002082P04LogP0 := by
  have hBridge1 : q11EdgeS000G002082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G002082P04LogP1_exact : (q11EdgeS000G002082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G002082P04LogP1 := by
  have hBridge1 : q11EdgeS000G002082P04LogP1 = N3.frac (119261860492210112866225) (3436130098826562846107569) := rfl
  have hBridge2 : q11EdgeS000G002082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082P04LogY = N3.frac (-345343105465) (1853680150087) := rfl
  have hInt4 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345343105465 : Int) * (-345343105465 : Int) * (3436130098826562846107569 : Int) = (119261860492210112866225 : Int) * 1853680150087 * 1853680150087 := rfl
  have hBridge8 : (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) = N3.frac (119261860492210112866225) (3436130098826562846107569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P04LogY ^ 2) = (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) := pow_two q11EdgeS000G002082P04LogY
  have hBridge10 : (q11EdgeS000G002082P04LogY ^ 2) = N3.frac (119261860492210112866225) (3436130098826562846107569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119261860492210112866225 : Int) * (3436130098826562846107569 : Int) = (119261860492210112866225 : Int) * 1 * 3436130098826562846107569 := rfl
  have hBridge15 : (q11EdgeS000G002082P04LogP0 * (q11EdgeS000G002082P04LogY ^ 2)) = N3.frac (119261860492210112866225) (3436130098826562846107569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119261860492210112866225 : Int) * 3436130098826562846107569 = (119261860492210112866225 : Int) * 3436130098826562846107569 := rfl
  have hBridge19 : (q11EdgeS000G002082P04LogP0 * (q11EdgeS000G002082P04LogY ^ 2)) = q11EdgeS000G002082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P04LogY ^ 2) 0 q11EdgeS000G002082P04LogP0 q11EdgeS000G002082P04LogP1 q11EdgeS000G002082P04LogP0_exact hBridge19
theorem q11EdgeS000G002082P04LogP2_exact : (q11EdgeS000G002082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G002082P04LogP2 := by
  have hBridge1 : q11EdgeS000G002082P04LogP2 = N3.frac (14223391368063387384742644564781953284745750625) (11806990056061844551480726111588968793574319089761) := rfl
  have hBridge2 : q11EdgeS000G002082P04LogP1 = N3.frac (119261860492210112866225) (3436130098826562846107569) := rfl
  have hBridge3 : q11EdgeS000G002082P04LogY = N3.frac (-345343105465) (1853680150087) := rfl
  have hInt4 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345343105465 : Int) * (-345343105465 : Int) * (3436130098826562846107569 : Int) = (119261860492210112866225 : Int) * 1853680150087 * 1853680150087 := rfl
  have hBridge8 : (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) = N3.frac (119261860492210112866225) (3436130098826562846107569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P04LogY ^ 2) = (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) := pow_two q11EdgeS000G002082P04LogY
  have hBridge10 : (q11EdgeS000G002082P04LogY ^ 2) = N3.frac (119261860492210112866225) (3436130098826562846107569) := hBridge9.trans hBridge8
  have hInt11 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11806990056061844551480726111588968793574319089761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119261860492210112866225 : Int) * (119261860492210112866225 : Int) * (11806990056061844551480726111588968793574319089761 : Int) = (14223391368063387384742644564781953284745750625 : Int) * 3436130098826562846107569 * 3436130098826562846107569 := rfl
  have hBridge15 : (q11EdgeS000G002082P04LogP1 * (q11EdgeS000G002082P04LogY ^ 2)) = N3.frac (14223391368063387384742644564781953284745750625) (11806990056061844551480726111588968793574319089761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11806990056061844551480726111588968793574319089761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11806990056061844551480726111588968793574319089761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14223391368063387384742644564781953284745750625 : Int) * 11806990056061844551480726111588968793574319089761 = (14223391368063387384742644564781953284745750625 : Int) * 11806990056061844551480726111588968793574319089761 := rfl
  have hBridge19 : (q11EdgeS000G002082P04LogP1 * (q11EdgeS000G002082P04LogY ^ 2)) = q11EdgeS000G002082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P04LogY ^ 2) 1 q11EdgeS000G002082P04LogP1 q11EdgeS000G002082P04LogP2 q11EdgeS000G002082P04LogP1_exact hBridge19
theorem q11EdgeS000G002082P04LogP3_exact : (q11EdgeS000G002082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G002082P04LogP3 := by
  have hBridge1 : q11EdgeS000G002082P04LogP3 = N3.frac (1696308117064081248019913727659058152928101616625383790734207835140625) (40570353908180030717442477356747381321883188679503225210078977549972501009) := rfl
  have hBridge2 : q11EdgeS000G002082P04LogP2 = N3.frac (14223391368063387384742644564781953284745750625) (11806990056061844551480726111588968793574319089761) := rfl
  have hBridge3 : q11EdgeS000G002082P04LogY = N3.frac (-345343105465) (1853680150087) := rfl
  have hInt4 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345343105465 : Int) * (-345343105465 : Int) * (3436130098826562846107569 : Int) = (119261860492210112866225 : Int) * 1853680150087 * 1853680150087 := rfl
  have hBridge8 : (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) = N3.frac (119261860492210112866225) (3436130098826562846107569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P04LogY ^ 2) = (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) := pow_two q11EdgeS000G002082P04LogY
  have hBridge10 : (q11EdgeS000G002082P04LogY ^ 2) = N3.frac (119261860492210112866225) (3436130098826562846107569) := hBridge9.trans hBridge8
  have hInt11 : (11806990056061844551480726111588968793574319089761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40570353908180030717442477356747381321883188679503225210078977549972501009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14223391368063387384742644564781953284745750625 : Int) * (119261860492210112866225 : Int) * (40570353908180030717442477356747381321883188679503225210078977549972501009 : Int) = (1696308117064081248019913727659058152928101616625383790734207835140625 : Int) * 11806990056061844551480726111588968793574319089761 * 3436130098826562846107569 := rfl
  have hBridge15 : (q11EdgeS000G002082P04LogP2 * (q11EdgeS000G002082P04LogY ^ 2)) = N3.frac (1696308117064081248019913727659058152928101616625383790734207835140625) (40570353908180030717442477356747381321883188679503225210078977549972501009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40570353908180030717442477356747381321883188679503225210078977549972501009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40570353908180030717442477356747381321883188679503225210078977549972501009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1696308117064081248019913727659058152928101616625383790734207835140625 : Int) * 40570353908180030717442477356747381321883188679503225210078977549972501009 = (1696308117064081248019913727659058152928101616625383790734207835140625 : Int) * 40570353908180030717442477356747381321883188679503225210078977549972501009 := rfl
  have hBridge19 : (q11EdgeS000G002082P04LogP2 * (q11EdgeS000G002082P04LogY ^ 2)) = q11EdgeS000G002082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P04LogY ^ 2) 2 q11EdgeS000G002082P04LogP2 q11EdgeS000G002082P04LogP3 q11EdgeS000G002082P04LogP2_exact hBridge19
theorem q11EdgeS000G002082P04LogP4_exact : (q11EdgeS000G002082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G002082P04LogP4 := by
  have hBridge1 : q11EdgeS000G002082P04LogP4 = N3.frac (202304862009100078585981269168968014353822125076471867283518432587036373957083748994687890625) (139405014183943279144705251298928853992334093317104877408323568135414119790458632073809903575037121) := rfl
  have hBridge2 : q11EdgeS000G002082P04LogP3 = N3.frac (1696308117064081248019913727659058152928101616625383790734207835140625) (40570353908180030717442477356747381321883188679503225210078977549972501009) := rfl
  have hBridge3 : q11EdgeS000G002082P04LogY = N3.frac (-345343105465) (1853680150087) := rfl
  have hInt4 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345343105465 : Int) * (-345343105465 : Int) * (3436130098826562846107569 : Int) = (119261860492210112866225 : Int) * 1853680150087 * 1853680150087 := rfl
  have hBridge8 : (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) = N3.frac (119261860492210112866225) (3436130098826562846107569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P04LogY ^ 2) = (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) := pow_two q11EdgeS000G002082P04LogY
  have hBridge10 : (q11EdgeS000G002082P04LogY ^ 2) = N3.frac (119261860492210112866225) (3436130098826562846107569) := hBridge9.trans hBridge8
  have hInt11 : (40570353908180030717442477356747381321883188679503225210078977549972501009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139405014183943279144705251298928853992334093317104877408323568135414119790458632073809903575037121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1696308117064081248019913727659058152928101616625383790734207835140625 : Int) * (119261860492210112866225 : Int) * (139405014183943279144705251298928853992334093317104877408323568135414119790458632073809903575037121 : Int) = (202304862009100078585981269168968014353822125076471867283518432587036373957083748994687890625 : Int) * 40570353908180030717442477356747381321883188679503225210078977549972501009 * 3436130098826562846107569 := rfl
  have hBridge15 : (q11EdgeS000G002082P04LogP3 * (q11EdgeS000G002082P04LogY ^ 2)) = N3.frac (202304862009100078585981269168968014353822125076471867283518432587036373957083748994687890625) (139405014183943279144705251298928853992334093317104877408323568135414119790458632073809903575037121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139405014183943279144705251298928853992334093317104877408323568135414119790458632073809903575037121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139405014183943279144705251298928853992334093317104877408323568135414119790458632073809903575037121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202304862009100078585981269168968014353822125076471867283518432587036373957083748994687890625 : Int) * 139405014183943279144705251298928853992334093317104877408323568135414119790458632073809903575037121 = (202304862009100078585981269168968014353822125076471867283518432587036373957083748994687890625 : Int) * 139405014183943279144705251298928853992334093317104877408323568135414119790458632073809903575037121 := rfl
  have hBridge19 : (q11EdgeS000G002082P04LogP3 * (q11EdgeS000G002082P04LogY ^ 2)) = q11EdgeS000G002082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P04LogY ^ 2) 3 q11EdgeS000G002082P04LogP3 q11EdgeS000G002082P04LogP4 q11EdgeS000G002082P04LogP3_exact hBridge19
theorem q11EdgeS000G002082P04LogP5_exact : (q11EdgeS000G002082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G002082P04LogP5 := by
  have hBridge1 : q11EdgeS000G002082P04LogP5 = N3.frac (24127254229825111261195519880099137373045042901174391175513352269451156541172745722075266272444147022498518056640625) (479013765164791415079483593610075643302811268802841335735458022227982883830991125036071139228597893490883772807069534068849) := rfl
  have hBridge2 : q11EdgeS000G002082P04LogP4 = N3.frac (202304862009100078585981269168968014353822125076471867283518432587036373957083748994687890625) (139405014183943279144705251298928853992334093317104877408323568135414119790458632073809903575037121) := rfl
  have hBridge3 : q11EdgeS000G002082P04LogY = N3.frac (-345343105465) (1853680150087) := rfl
  have hInt4 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345343105465 : Int) * (-345343105465 : Int) * (3436130098826562846107569 : Int) = (119261860492210112866225 : Int) * 1853680150087 * 1853680150087 := rfl
  have hBridge8 : (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) = N3.frac (119261860492210112866225) (3436130098826562846107569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P04LogY ^ 2) = (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) := pow_two q11EdgeS000G002082P04LogY
  have hBridge10 : (q11EdgeS000G002082P04LogY ^ 2) = N3.frac (119261860492210112866225) (3436130098826562846107569) := hBridge9.trans hBridge8
  have hInt11 : (139405014183943279144705251298928853992334093317104877408323568135414119790458632073809903575037121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (479013765164791415079483593610075643302811268802841335735458022227982883830991125036071139228597893490883772807069534068849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202304862009100078585981269168968014353822125076471867283518432587036373957083748994687890625 : Int) * (119261860492210112866225 : Int) * (479013765164791415079483593610075643302811268802841335735458022227982883830991125036071139228597893490883772807069534068849 : Int) = (24127254229825111261195519880099137373045042901174391175513352269451156541172745722075266272444147022498518056640625 : Int) * 139405014183943279144705251298928853992334093317104877408323568135414119790458632073809903575037121 * 3436130098826562846107569 := rfl
  have hBridge15 : (q11EdgeS000G002082P04LogP4 * (q11EdgeS000G002082P04LogY ^ 2)) = N3.frac (24127254229825111261195519880099137373045042901174391175513352269451156541172745722075266272444147022498518056640625) (479013765164791415079483593610075643302811268802841335735458022227982883830991125036071139228597893490883772807069534068849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (479013765164791415079483593610075643302811268802841335735458022227982883830991125036071139228597893490883772807069534068849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (479013765164791415079483593610075643302811268802841335735458022227982883830991125036071139228597893490883772807069534068849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24127254229825111261195519880099137373045042901174391175513352269451156541172745722075266272444147022498518056640625 : Int) * 479013765164791415079483593610075643302811268802841335735458022227982883830991125036071139228597893490883772807069534068849 = (24127254229825111261195519880099137373045042901174391175513352269451156541172745722075266272444147022498518056640625 : Int) * 479013765164791415079483593610075643302811268802841335735458022227982883830991125036071139228597893490883772807069534068849 := rfl
  have hBridge19 : (q11EdgeS000G002082P04LogP4 * (q11EdgeS000G002082P04LogY ^ 2)) = q11EdgeS000G002082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P04LogY ^ 2) 4 q11EdgeS000G002082P04LogP4 q11EdgeS000G002082P04LogP5 q11EdgeS000G002082P04LogP4_exact hBridge19
theorem q11EdgeS000G002082P04LogP6_exact : (q11EdgeS000G002082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G002082P04LogP6 := by
  have hBridge1 : q11EdgeS000G002082P04LogP6 = N3.frac (2877461228017488771331446074083365203815777865802615694357103145590991882302489745387237173734505067510838757214939636119383178613525390625) (1645953616234978692305937321050258117082838437431706290656117928718919530570526427198998675313906421991681276171276386304358132674127452094506018081) := rfl
  have hBridge2 : q11EdgeS000G002082P04LogP5 = N3.frac (24127254229825111261195519880099137373045042901174391175513352269451156541172745722075266272444147022498518056640625) (479013765164791415079483593610075643302811268802841335735458022227982883830991125036071139228597893490883772807069534068849) := rfl
  have hBridge3 : q11EdgeS000G002082P04LogY = N3.frac (-345343105465) (1853680150087) := rfl
  have hInt4 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345343105465 : Int) * (-345343105465 : Int) * (3436130098826562846107569 : Int) = (119261860492210112866225 : Int) * 1853680150087 * 1853680150087 := rfl
  have hBridge8 : (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) = N3.frac (119261860492210112866225) (3436130098826562846107569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P04LogY ^ 2) = (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) := pow_two q11EdgeS000G002082P04LogY
  have hBridge10 : (q11EdgeS000G002082P04LogY ^ 2) = N3.frac (119261860492210112866225) (3436130098826562846107569) := hBridge9.trans hBridge8
  have hInt11 : (479013765164791415079483593610075643302811268802841335735458022227982883830991125036071139228597893490883772807069534068849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1645953616234978692305937321050258117082838437431706290656117928718919530570526427198998675313906421991681276171276386304358132674127452094506018081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24127254229825111261195519880099137373045042901174391175513352269451156541172745722075266272444147022498518056640625 : Int) * (119261860492210112866225 : Int) * (1645953616234978692305937321050258117082838437431706290656117928718919530570526427198998675313906421991681276171276386304358132674127452094506018081 : Int) = (2877461228017488771331446074083365203815777865802615694357103145590991882302489745387237173734505067510838757214939636119383178613525390625 : Int) * 479013765164791415079483593610075643302811268802841335735458022227982883830991125036071139228597893490883772807069534068849 * 3436130098826562846107569 := rfl
  have hBridge15 : (q11EdgeS000G002082P04LogP5 * (q11EdgeS000G002082P04LogY ^ 2)) = N3.frac (2877461228017488771331446074083365203815777865802615694357103145590991882302489745387237173734505067510838757214939636119383178613525390625) (1645953616234978692305937321050258117082838437431706290656117928718919530570526427198998675313906421991681276171276386304358132674127452094506018081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1645953616234978692305937321050258117082838437431706290656117928718919530570526427198998675313906421991681276171276386304358132674127452094506018081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1645953616234978692305937321050258117082838437431706290656117928718919530570526427198998675313906421991681276171276386304358132674127452094506018081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2877461228017488771331446074083365203815777865802615694357103145590991882302489745387237173734505067510838757214939636119383178613525390625 : Int) * 1645953616234978692305937321050258117082838437431706290656117928718919530570526427198998675313906421991681276171276386304358132674127452094506018081 = (2877461228017488771331446074083365203815777865802615694357103145590991882302489745387237173734505067510838757214939636119383178613525390625 : Int) * 1645953616234978692305937321050258117082838437431706290656117928718919530570526427198998675313906421991681276171276386304358132674127452094506018081 := rfl
  have hBridge19 : (q11EdgeS000G002082P04LogP5 * (q11EdgeS000G002082P04LogY ^ 2)) = q11EdgeS000G002082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P04LogY ^ 2) 5 q11EdgeS000G002082P04LogP5 q11EdgeS000G002082P04LogP6 q11EdgeS000G002082P04LogP5_exact hBridge19
def q11EdgeS000G002082P04LogPositive : QI := ⟨((1109724796091 : Rat) / 1099511627776), ((1109724797577 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082P04LogPositive_exact : logPos q11EdgeS000G002082P04LogArgument q11EdgeS000G002082P04LogK = q11EdgeS000G002082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G002082P04LogArgument q11EdgeS000G002082P04LogK q11EdgeS000G002082P04LogDown q11EdgeS000G002082P04LogUp q11EdgeS000G002082P04LogY q11EdgeS000G002082P04LogH0 q11EdgeS000G002082P04LogP6 q11EdgeS000G002082P04LogPositive
    q11EdgeS000G002082P04LogDown_exact q11EdgeS000G002082P04LogUp_exact q11EdgeS000G002082P04LogY_exact q11EdgeS000G002082P04LogH0_exact q11EdgeS000G002082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P04LogDown = N3.frac (754168522311) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G002082P04LogUp = N3.frac (94271065289) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G002082P04LogY = N3.frac (-345343105465) (1853680150087) := rfl
  have hBridge7 : q11EdgeS000G002082P04LogH0 = N3.frac (335879092974913658555902726487822084215502076687484707386824443351620356212994845721978675509494362071291184721133492343206332) (331956539259200450650082130371782420808848209280369045664672409403992138494876849649997299485418340189182454555299187109712357) := rfl
  have hBridge8 : q11EdgeS000G002082P04LogP6 = N3.frac (2877461228017488771331446074083365203815777865802615694357103145590991882302489745387237173734505067510838757214939636119383178613525390625) (1645953616234978692305937321050258117082838437431706290656117928718919530570526427198998675313906421991681276171276386304358132674127452094506018081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (754168522311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754168522310 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G002082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1853680150087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1853680150086 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-345343105465 : Int) * 1 < (0 : Int) * 1853680150087 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345343105464 rfl
  have hBridge16 : q11EdgeS000G002082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G002082P04LogY) = N3.frac (345343105465) (1853680150087) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-345343105465) (1853680150087))
  have hInt18 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (331956539259200450650082130371782420808848209280369045664672409403992138494876849649997299485418340189182454555299187109712357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (615341247516355799156662280146442338914653940516435678830438908537680057502151408939788727529274956709866156333894054002720697659158525059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-345343105465 : Int) * (335879092974913658555902726487822084215502076687484707386824443351620356212994845721978675509494362071291184721133492343206332 : Int) * (615341247516355799156662280146442338914653940516435678830438908537680057502151408939788727529274956709866156333894054002720697659158525059 : Int) = (-115993529028724148185940114871764991067390245457412549148662778291818546754305147009666685804956324089608807453875200260623674288131804380 : Int) * 1853680150087 * 331956539259200450650082130371782420808848209280369045664672409403992138494876849649997299485418340189182454555299187109712357 := rfl
  have hBridge22 : (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogH0) = N3.frac (-115993529028724148185940114871764991067390245457412549148662778291818546754305147009666685804956324089608807453875200260623674288131804380) (615341247516355799156662280146442338914653940516435678830438908537680057502151408939788727529274956709866156333894054002720697659158525059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (615341247516355799156662280146442338914653940516435678830438908537680057502151408939788727529274956709866156333894054002720697659158525059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (615341247516355799156662280146442338914653940516435678830438908537680057502151408939788727529274956709866156333894054002720697659158525059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-115993529028724148185940114871764991067390245457412549148662778291818546754305147009666685804956324089608807453875200260623674288131804380 : Int) * (615341247516355799156662280146442338914653940516435678830438908537680057502151408939788727529274956709866156333894054002720697659158525059 : Int) = (-231987058057448296371880229743529982134780490914825098297325556583637093508610294019333371609912648179217614907750400521247348576263608760 : Int) * 1 * 615341247516355799156662280146442338914653940516435678830438908537680057502151408939788727529274956709866156333894054002720697659158525059 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogH0)) = N3.frac (-231987058057448296371880229743529982134780490914825098297325556583637093508610294019333371609912648179217614907750400521247348576263608760) (615341247516355799156662280146442338914653940516435678830438908537680057502151408939788727529274956709866156333894054002720697659158525059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1645953616234978692305937321050258117082838437431706290656117928718919530570526427198998675313906421991681276171276386304358132674127452094506018081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3051071546378695702212916885405657170944205973310377875675934727812458323064449012308839743471996238155812905478639308483021574637575634060310818104512815723047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345343105465 : Int) * (2877461228017488771331446074083365203815777865802615694357103145590991882302489745387237173734505067510838757214939636119383178613525390625 : Int) * (3051071546378695702212916885405657170944205973310377875675934727812458323064449012308839743471996238155812905478639308483021574637575634060310818104512815723047 : Int) = (993711396338692037622368850033131792783463395940885328609229276979713159363947583173345644553963711438972533963488428429984868382677631450064697265625 : Int) * 1853680150087 * 1645953616234978692305937321050258117082838437431706290656117928718919530570526427198998675313906421991681276171276386304358132674127452094506018081 := rfl
  have hBridge32 : ((-q11EdgeS000G002082P04LogY) * q11EdgeS000G002082P04LogP6) = N3.frac (993711396338692037622368850033131792783463395940885328609229276979713159363947583173345644553963711438972533963488428429984868382677631450064697265625) (3051071546378695702212916885405657170944205973310377875675934727812458323064449012308839743471996238155812905478639308483021574637575634060310818104512815723047) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1853680150087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-345343105465 : Int) * (-345343105465 : Int) * (3436130098826562846107569 : Int) = (119261860492210112866225 : Int) * 1853680150087 * 1853680150087 := rfl
  have hBridge37 : (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) = N3.frac (119261860492210112866225) (3436130098826562846107569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G002082P04LogY ^ 2) = (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogY) := pow_two q11EdgeS000G002082P04LogY
  have hBridge39 : (q11EdgeS000G002082P04LogY ^ 2) = N3.frac (119261860492210112866225) (3436130098826562846107569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3436130098826562846107569 - (119261860492210112866225 : Int) * 1) * (3436130098826562846107569 : Int) = (3316868238334352733241344 : Int) * 1 * 3436130098826562846107569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G002082P04LogY ^ 2)) = N3.frac (3316868238334352733241344) (3436130098826562846107569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3051071546378695702212916885405657170944205973310377875675934727812458323064449012308839743471996238155812905478639308483021574637575634060310818104512815723047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3436130098826562846107569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2945174371751858533496496745742293052180500989384122076026781738215994450311202645926253704947917088327488925131690451897993827955801504823034856322622786895872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3316868238334352733241344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (993711396338692037622368850033131792783463395940885328609229276979713159363947583173345644553963711438972533963488428429984868382677631450064697265625 : Int) * 3436130098826562846107569 * (2945174371751858533496496745742293052180500989384122076026781738215994450311202645926253704947917088327488925131690451897993827955801504823034856322622786895872 : Int) = (993711396338692037622368850033131792783463395940885328609229276979713159363947583173345644553963711438972533963488428429984868382677631450064697265625 : Int) * 3051071546378695702212916885405657170944205973310377875675934727812458323064449012308839743471996238155812905478639308483021574637575634060310818104512815723047 * (3316868238334352733241344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G002082P04LogY) * q11EdgeS000G002082P04LogP6) / ((1 : Rat) - (q11EdgeS000G002082P04LogY ^ 2))) = N3.frac (993711396338692037622368850033131792783463395940885328609229276979713159363947583173345644553963711438972533963488428429984868382677631450064697265625) (2945174371751858533496496745742293052180500989384122076026781738215994450311202645926253704947917088327488925131690451897993827955801504823034856322622786895872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2945174371751858533496496745742293052180500989384122076026781738215994450311202645926253704947917088327488925131690451897993827955801504823034856322622786895872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1472587185875929266748248372871146526090250494692061038013390869107997225155601322963126852473958544163744462565845225948996913977900752411517428161311393447936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (993711396338692037622368850033131792783463395940885328609229276979713159363947583173345644553963711438972533963488428429984868382677631450064697265625 : Int) * (1472587185875929266748248372871146526090250494692061038013390869107997225155601322963126852473958544163744462565845225948996913977900752411517428161311393447936 : Int) = (993711396338692037622368850033131792783463395940885328609229276979713159363947583173345644553963711438972533963488428429984868382677631450064697265625 : Int) * 1 * 2945174371751858533496496745742293052180500989384122076026781738215994450311202645926253704947917088327488925131690451897993827955801504823034856322622786895872 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G002082P04LogY) * q11EdgeS000G002082P04LogP6) / ((1 : Rat) - (q11EdgeS000G002082P04LogY ^ 2)))) = N3.frac (993711396338692037622368850033131792783463395940885328609229276979713159363947583173345644553963711438972533963488428429984868382677631450064697265625) (1472587185875929266748248372871146526090250494692061038013390869107997225155601322963126852473958544163744462565845225948996913977900752411517428161311393447936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G002082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G002082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G002082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G002082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((94271065289 : Int) * 1099511627776 - (754168522311 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G002082P04LogUp - q11EdgeS000G002082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (754168522311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (754168522311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (754168522311 : Int) = (1 : Int) * 1099511627776 * (754168522311 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G002082P04LogUp - q11EdgeS000G002082P04LogDown) / q11EdgeS000G002082P04LogDown) = N3.frac (1) (754168522311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (615341247516355799156662280146442338914653940516435678830438908537680057502151408939788727529274956709866156333894054002720697659158525059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1472587185875929266748248372871146526090250494692061038013390869107997225155601322963126852473958544163744462565845225948996913977900752411517428161311393447936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (113389213312446553539615124711078282508949288091288699927031096921315786336981301868160767640494807900608323617570082398072762376298357935686841968420977295491072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-231987058057448296371880229743529982134780490914825098297325556583637093508610294019333371609912648179217614907750400521247348576263608760 : Int) * 1472587185875929266748248372871146526090250494692061038013390869107997225155601322963126852473958544163744462565845225948996913977900752411517428161311393447936 - (993711396338692037622368850033131792783463395940885328609229276979713159363947583173345644553963711438972533963488428429984868382677631450064697265625 : Int) * 615341247516355799156662280146442338914653940516435678830438908537680057502151408939788727529274956709866156333894054002720697659158525059) * (113389213312446553539615124711078282508949288091288699927031096921315786336981301868160767640494807900608323617570082398072762376298357935686841968420977295491072 : Int) = (-42748361441814540879258529331056091705137428387596596119026888281243413268287935947438960557648164582643891093325565394578440099261227801031726593440454215707205 : Int) * 615341247516355799156662280146442338914653940516435678830438908537680057502151408939788727529274956709866156333894054002720697659158525059 * 1472587185875929266748248372871146526090250494692061038013390869107997225155601322963126852473958544163744462565845225948996913977900752411517428161311393447936 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P04LogY) * q11EdgeS000G002082P04LogP6) / ((1 : Rat) - (q11EdgeS000G002082P04LogY ^ 2))))) = N3.frac (-42748361441814540879258529331056091705137428387596596119026888281243413268287935947438960557648164582643891093325565394578440099261227801031726593440454215707205) (113389213312446553539615124711078282508949288091288699927031096921315786336981301868160767640494807900608323617570082398072762376298357935686841968420977295491072) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G002082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (113389213312446553539615124711078282508949288091288699927031096921315786336981301868160767640494807900608323617570082398072762376298357935686841968420977295491072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (54068190246794964570815622668780461554026264234203672374263332806260960739603663381653198070762065840057527359757462691341763675831965415805264457903374336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-42748361441814540879258529331056091705137428387596596119026888281243413268287935947438960557648164582643891093325565394578440099261227801031726593440454215707205 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 113389213312446553539615124711078282508949288091288699927031096921315786336981301868160767640494807900608323617570082398072762376298357935686841968420977295491072) * (54068190246794964570815622668780461554026264234203672374263332806260960739603663381653198070762065840057527359757462691341763675831965415805264457903374336000000000000000000000 : Int) = (54570420067334437541830137474364498139563161122196764996159449468242745821575389110710662557726773058684864504119322128170491402036409410965340421870811910422445532430877828599 : Int) * 113389213312446553539615124711078282508949288091288699927031096921315786336981301868160767640494807900608323617570082398072762376298357935686841968420977295491072 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P04LogY) * q11EdgeS000G002082P04LogP6) / ((1 : Rat) - (q11EdgeS000G002082P04LogY ^ 2))))) + ((q11EdgeS000G002082P04LogK : Rat) * L2.lo)) = N3.frac (54570420067334437541830137474364498139563161122196764996159449468242745821575389110710662557726773058684864504119322128170491402036409410965340421870811910422445532430877828599) (54068190246794964570815622668780461554026264234203672374263332806260960739603663381653198070762065840057527359757462691341763675831965415805264457903374336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (615341247516355799156662280146442338914653940516435678830438908537680057502151408939788727529274956709866156333894054002720697659158525059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1472587185875929266748248372871146526090250494692061038013390869107997225155601322963126852473958544163744462565845225948996913977900752411517428161311393447936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (113389213312446553539615124711078282508949288091288699927031096921315786336981301868160767640494807900608323617570082398072762376298357935686841968420977295491072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-231987058057448296371880229743529982134780490914825098297325556583637093508610294019333371609912648179217614907750400521247348576263608760 : Int) * 1472587185875929266748248372871146526090250494692061038013390869107997225155601322963126852473958544163744462565845225948996913977900752411517428161311393447936 + (993711396338692037622368850033131792783463395940885328609229276979713159363947583173345644553963711438972533963488428429984868382677631450064697265625 : Int) * 615341247516355799156662280146442338914653940516435678830438908537680057502151408939788727529274956709866156333894054002720697659158525059) * (113389213312446553539615124711078282508949288091288699927031096921315786336981301868160767640494807900608323617570082398072762376298357935686841968420977295491072 : Int) = (-42748361288782985843099955537211288800035132298943233144130547675422104613412109405391032748952935321333479531723795164201222121043558070099371350130490836800955 : Int) * 615341247516355799156662280146442338914653940516435678830438908537680057502151408939788727529274956709866156333894054002720697659158525059 * 1472587185875929266748248372871146526090250494692061038013390869107997225155601322963126852473958544163744462565845225948996913977900752411517428161311393447936 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P04LogY) * q11EdgeS000G002082P04LogP6) / ((1 : Rat) - (q11EdgeS000G002082P04LogY ^ 2))))) = N3.frac (-42748361288782985843099955537211288800035132298943233144130547675422104613412109405391032748952935321333479531723795164201222121043558070099371350130490836800955) (113389213312446553539615124711078282508949288091288699927031096921315786336981301868160767640494807900608323617570082398072762376298357935686841968420977295491072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (113389213312446553539615124711078282508949288091288699927031096921315786336981301868160767640494807900608323617570082398072762376298357935686841968420977295491072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (754168522311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (37796404437482184513205041570359427502983096030429566642343698973771928778993767289386922546831602633536107872523360799357587458766119311895613989473659098497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-42748361288782985843099955537211288800035132298943233144130547675422104613412109405391032748952935321333479531723795164201222121043558070099371350130490836800955 : Int) * 754168522311 + (1 : Int) * 113389213312446553539615124711078282508949288091288699927031096921315786336981301868160767640494807900608323617570082398072762376298357935686841968420977295491072) * (37796404437482184513205041570359427502983096030429566642343698973771928778993767289386922546831602633536107872523360799357587458766119311895613989473659098497024 : Int) = (-14249453762877545291648546447076776335442902281594753579652630049487926765343089106696649155112800741023808077215699360592276088949537202431945432064085954753001 : Int) * 113389213312446553539615124711078282508949288091288699927031096921315786336981301868160767640494807900608323617570082398072762376298357935686841968420977295491072 * 754168522311 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P04LogY) * q11EdgeS000G002082P04LogP6) / ((1 : Rat) - (q11EdgeS000G002082P04LogY ^ 2))))) + ((q11EdgeS000G002082P04LogUp - q11EdgeS000G002082P04LogDown) / q11EdgeS000G002082P04LogDown)) = N3.frac (-14249453762877545291648546447076776335442902281594753579652630049487926765343089106696649155112800741023808077215699360592276088949537202431945432064085954753001) (37796404437482184513205041570359427502983096030429566642343698973771928778993767289386922546831602633536107872523360799357587458766119311895613989473659098497024) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G002082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (37796404437482184513205041570359427502983096030429566642343698973771928778993767289386922546831602633536107872523360799357587458766119311895613989473659098497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (18022730082264988190271874222926820518008754744734557458087777602086986913201221127217732690254021946685842453252487563780587891943988471935088152634458112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-14249453762877545291648546447076776335442902281594753579652630049487926765343089106696649155112800741023808077215699360592276088949537202431945432064085954753001 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 37796404437482184513205041570359427502983096030429566642343698973771928778993767289386922546831602633536107872523360799357587458766119311895613989473659098497024) * (18022730082264988190271874222926820518008754744734557458087777602086986913201221127217732690254021946685842453252487563780587891943988471935088152634458112000000000000000000000 : Int) = (18190140046792420604111961504791436482790170393939285604208736178109871746273231704314030340392675803005833524306981018120420911218518642990878648504894575577708590374838869507 : Int) * 37796404437482184513205041570359427502983096030429566642343698973771928778993767289386922546831602633536107872523360799357587458766119311895613989473659098497024 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P04LogY) * q11EdgeS000G002082P04LogP6) / ((1 : Rat) - (q11EdgeS000G002082P04LogY ^ 2))))) + ((q11EdgeS000G002082P04LogUp - q11EdgeS000G002082P04LogDown) / q11EdgeS000G002082P04LogDown)) + ((q11EdgeS000G002082P04LogK : Rat) * L2.hi)) = N3.frac (18190140046792420604111961504791436482790170393939285604208736178109871746273231704314030340392675803005833524306981018120420911218518642990878648504894575577708590374838869507) (18022730082264988190271874222926820518008754744734557458087777602086986913201221127217732690254021946685842453252487563780587891943988471935088152634458112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (54068190246794964570815622668780461554026264234203672374263332806260960739603663381653198070762065840057527359757462691341763675831965415805264457903374336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109724796091 : Int) * 54068190246794964570815622668780461554026264234203672374263332806260960739603663381653198070762065840057527359757462691341763675831965415805264457903374336000000000000000000000 ≤ (54570420067334437541830137474364498139563161122196764996159449468242745821575389110710662557726773058684864504119322128170491402036409410965340421870811910422445532430877828599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21045922365122348862771890889753853670567332595867838505583611693746647456366925451151708674581575721735046113654739947926506834605661657995216412868866593773479527474815565824 rfl
  have hInt115 : (54570420067334437541830137474364498139563161122196764996159449468242745821575389110710662557726773058684864504119322128170491402036409410965340421870811910422445532430877828599 : Int) * 1099511627776 < ((1109724796091 : Int)+1) * 54068190246794964570815622668780461554026264234203672374263332806260960739603663381653198070762065840057527359757462691341763675831965415805264457903374336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33022267881672615708043731779026607883458931638335833868679721112514313283236737930501489396180490118322481246102722743415256841226303757810048045034507742226520472525184434175 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P04LogY) * q11EdgeS000G002082P04LogP6) / ((1 : Rat) - (q11EdgeS000G002082P04LogY ^ 2))))) + ((q11EdgeS000G002082P04LogK : Rat) * L2.lo))) = N3.frac (1109724796091) 1099511627776 := root129_rdn_cert (1109724796091 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (18022730082264988190271874222926820518008754744734557458087777602086986913201221127217732690254021946685842453252487563780587891943988471935088152634458112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109724797577 : Int)-1) * 18022730082264988190271874222926820518008754744734557458087777602086986913201221127217732690254021946685842453252487563780587891943988471935088152634458112000000000000000000000 < (18190140046792420604111961504791436482790170393939285604208736178109871746273231704314030340392675803005833524306981018120420911218518642990878648504894575577708590374838869507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13739338964897878641884552969383638396200752569711088157637915323486455308617267270379922385383951433795557019047460414323444642060338744109764035067891271217491405357220626431 rfl
  have hInt119 : (18190140046792420604111961504791436482790170393939285604208736178109871746273231704314030340392675803005833524306981018120420911218518642990878648504894575577708590374838869507 : Int) * 1099511627776 ≤ (1109724797577 : Int) * 18022730082264988190271874222926820518008754744734557458087777602086986913201221127217732690254021946685842453252487563780587891943988471935088152634458112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4283391117367109548387321253543182121808002175023469300449862278600531604583953856837810304870070512890285434205027149457143249883649727825324117566566840782508594642779373568 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P04LogY) * q11EdgeS000G002082P04LogP6) / ((1 : Rat) - (q11EdgeS000G002082P04LogY ^ 2))))) + ((q11EdgeS000G002082P04LogUp - q11EdgeS000G002082P04LogDown) / q11EdgeS000G002082P04LogDown)) + ((q11EdgeS000G002082P04LogK : Rat) * L2.hi))) = N3.frac (1109724797577) 1099511627776 := root129_rup_cert (1109724797577 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G002082P04LogPositive.lo = N3.frac (1109724796091) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G002082P04LogPositive.hi = N3.frac (1109724797577) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109724796091 : Int) * 1099511627776 = (1109724796091 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P04LogY) * q11EdgeS000G002082P04LogP6) / ((1 : Rat) - (q11EdgeS000G002082P04LogY ^ 2))))) + ((q11EdgeS000G002082P04LogK : Rat) * L2.lo))) = q11EdgeS000G002082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109724797577 : Int) * 1099511627776 = (1109724797577 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G002082P04LogY * q11EdgeS000G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P04LogY) * q11EdgeS000G002082P04LogP6) / ((1 : Rat) - (q11EdgeS000G002082P04LogY ^ 2))))) + ((q11EdgeS000G002082P04LogUp - q11EdgeS000G002082P04LogDown) / q11EdgeS000G002082P04LogDown)) + ((q11EdgeS000G002082P04LogK : Rat) * L2.hi))) = q11EdgeS000G002082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G002082P04LogValue : QI := ⟨((1109724796091 : Rat) / 1099511627776), ((1109724797577 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082P04LogValue_exact : logI q11EdgeS000G002082P04LogArgument = q11EdgeS000G002082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G002082P04LogArgument q11EdgeS000G002082P04LogK q11EdgeS000G002082P04LogPositive q11EdgeS000G002082P04LogValue q11EdgeS000G002082P04LogK_exact q11EdgeS000G002082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P04LogArgument = N3.frac (4286983244456715895851786820533557845773641) (1562511489776998830916296564343866025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562511489776998830916296564343866025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562511489776998830916296564343866024999999 rfl
  have hInt7 : (0 : Int) * 1562511489776998830916296564343866025000000 < (4286983244456715895851786820533557845773641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4286983244456715895851786820533557845773640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G002082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082P04LogPositive.lo = N3.frac (1109724796091) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G002082P04LogPositive.hi = N3.frac (1109724797577) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G002082P04LogValue.lo = N3.frac (1109724796091) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G002082P04LogValue.hi = N3.frac (1109724797577) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1109724796091 : Int) * 1099511627776 = (1109724796091 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G002082P04LogPositive.lo = q11EdgeS000G002082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1109724797577 : Int) * 1099511627776 = (1109724797577 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G002082P04LogPositive.hi = q11EdgeS000G002082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G002082P04AtanMagnitude : Rat := ((2070495862768703985379 : Rat) / 5488780775000000000)
def q11EdgeS000G002082P04AtanReduced : Rat := ((5488780775000000000 : Rat) / 2070495862768703985379)
def q11EdgeS000G002082P04AtanRatio : Rat := ((5488780775000000000 : Rat) / 2070495862768703985379)
def q11EdgeS000G002082P04AtanDown : Rat := ((1457375113 : Rat) / 549755813888)
def q11EdgeS000G002082P04AtanUp : Rat := ((2914750227 : Rat) / 1099511627776)
def q11EdgeS000G002082P04AtanIndex : Nat := 0
theorem q11EdgeS000G002082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G002082P04AtanArgument = q11EdgeS000G002082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G002082P04AtanArgument = N3.frac (2070495862768703985379) (5488780775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (0 : Int) * 5488780775000000000 ≤ (2070495862768703985379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2070495862768703985379 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G002082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G002082P04AtanMagnitude = N3.frac (2070495862768703985379) (5488780775000000000) := rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2070495862768703985379 : Int) * 5488780775000000000 = (2070495862768703985379 : Int) * 5488780775000000000 := rfl
  have hBridge11 : q11EdgeS000G002082P04AtanArgument = q11EdgeS000G002082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G002082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G002082P04AtanMagnitude = q11EdgeS000G002082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G002082P04AtanMagnitude = N3.frac (2070495862768703985379) (5488780775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (1 : Int) * 5488780775000000000 < (2070495862768703985379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2065007081993703985378 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G002082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2070495862768703985379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2070495862768703985379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5488780775000000000 * (2070495862768703985379 : Int) = (5488780775000000000 : Int) * 1 * (2070495862768703985379 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G002082P04AtanMagnitude) = N3.frac (5488780775000000000) (2070495862768703985379) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G002082P04AtanReduced = N3.frac (5488780775000000000) (2070495862768703985379) := rfl
  have hInt14 : (2070495862768703985379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2070495862768703985379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5488780775000000000 : Int) * 2070495862768703985379 = (5488780775000000000 : Int) * 2070495862768703985379 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G002082P04AtanMagnitude) = q11EdgeS000G002082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G002082P04AtanIndex_exact : atIdx q11EdgeS000G002082P04AtanReduced = q11EdgeS000G002082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G002082P04AtanReduced = N3.frac (5488780775000000000) (2070495862768703985379) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2070495862768703985379 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2070495862768703985378 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5488780775000000000 : Int) * 8 < (1 : Int) * 2070495862768703985379 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2026585616568703985378 rfl
  have hBridge13 : q11EdgeS000G002082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G002082P04AtanIndex]
theorem q11EdgeS000G002082P04AtanRatio_exact : (q11EdgeS000G002082P04AtanReduced - (q11EdgeS000G002082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G002082P04AtanReduced * ((q11EdgeS000G002082P04AtanIndex : Rat) / 4)) = q11EdgeS000G002082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G002082P04AtanReduced = N3.frac (5488780775000000000) (2070495862768703985379) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G002082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G002082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G002082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G002082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2070495862768703985379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2070495862768703985379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5488780775000000000 : Int) * 1 - (0 : Int) * 2070495862768703985379) * (2070495862768703985379 : Int) = (5488780775000000000 : Int) * 2070495862768703985379 * 1 := rfl
  have hBridge16 : (q11EdgeS000G002082P04AtanReduced - ((q11EdgeS000G002082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (5488780775000000000) (2070495862768703985379) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2070495862768703985379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5488780775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2070495862768703985379 * 1 := rfl
  have hBridge22 : (q11EdgeS000G002082P04AtanReduced * ((q11EdgeS000G002082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G002082P04AtanReduced * ((q11EdgeS000G002082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2070495862768703985379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2070495862768703985379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5488780775000000000 : Int) * 1 * (2070495862768703985379 : Int) = (5488780775000000000 : Int) * 2070495862768703985379 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082P04AtanReduced - ((q11EdgeS000G002082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082P04AtanReduced * ((q11EdgeS000G002082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5488780775000000000) (2070495862768703985379) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G002082P04AtanRatio = N3.frac (5488780775000000000) (2070495862768703985379) := rfl
  have hInt35 : (2070495862768703985379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2070495862768703985379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5488780775000000000 : Int) * 2070495862768703985379 = (5488780775000000000 : Int) * 2070495862768703985379 := rfl
  have hBridge38 : ((q11EdgeS000G002082P04AtanReduced - ((q11EdgeS000G002082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082P04AtanReduced * ((q11EdgeS000G002082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G002082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G002082P04AtanDown_exact : rdn q11EdgeS000G002082P04AtanRatio = q11EdgeS000G002082P04AtanDown := by
  have hBridge1 : q11EdgeS000G002082P04AtanRatio = N3.frac (5488780775000000000) (2070495862768703985379) := rfl
  have hInt2 : 0 < (2070495862768703985379 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2914750226 : Int) * 2070495862768703985379 ≤ (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 488719879289459054346 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 < ((2914750226 : Int)+1) * 2070495862768703985379 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581775983479244931032 rfl
  have hBridge5 : (rdn q11EdgeS000G002082P04AtanRatio) = N3.frac (2914750226) 1099511627776 := root129_rdn_cert (2914750226 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082P04AtanDown = N3.frac (1457375113) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2914750226 : Int) * 549755813888 = (1457375113 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G002082P04AtanRatio) = q11EdgeS000G002082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G002082P04AtanUp_exact : rup q11EdgeS000G002082P04AtanRatio = q11EdgeS000G002082P04AtanUp := by
  have hBridge1 : q11EdgeS000G002082P04AtanRatio = N3.frac (5488780775000000000) (2070495862768703985379) := rfl
  have hInt2 : 0 < (2070495862768703985379 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2914750227 : Int)-1) * 2070495862768703985379 < (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488719879289459054345 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 ≤ (2914750227 : Int) * 2070495862768703985379 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1581775983479244931033 rfl
  have hBridge5 : (rup q11EdgeS000G002082P04AtanRatio) = N3.frac (2914750227) 1099511627776 := root129_rup_cert (2914750227 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082P04AtanUp = N3.frac (2914750227) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2914750227 : Int) * 1099511627776 = (2914750227 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G002082P04AtanRatio) = q11EdgeS000G002082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G002082P04AtanH0 : Rat := ((8737768425825427323993560348349681525247926152762068610030313166643237048996820478818453281497563304103575440031546082197 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G002082P04AtanH1 : Rat := ((9636932125425475593037888187945565502993831624721337891690206744444279474955827315804737654296827 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G002082P04AtanH2 : Rat := ((19131544839341419904718005820833827364180866377434033125211689936669976437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G002082P04AtanH3 : Rat := ((9042991953263822516384675910556768621452459237535 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G002082P04AtanH4 : Rat := ((3324526888460250304577063 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G002082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082P04AtanP1 : Rat := ((2123942219991762769 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G002082P04AtanP2 : Rat := ((4511130553863537594606482211974547361 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G002082P04AtanP3 : Rat := ((9581380643245592391298619954047772757340056107267002609 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G002082P04AtanP4 : Rat := ((20350298874001147463132557013877555333737659174155518666396732900832064321 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G002082P04AtanP5 : Rat := ((43222858967941867312648943952412778827967625094959959749541328040960372714578078813981064849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G002082P04AtanP6 : Rat := ((91802855030761321817173673343317533247000478665759089133122870136857950892308223027605833210622056719212806881 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G002082P04AtanH6_exact : hsum (-q11EdgeS000G002082P04AtanDown ^ 2) 6 0 = q11EdgeS000G002082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G002082P04AtanDown = N3.frac (1457375113) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1457375113 : Int) * (1457375113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2123942219991762769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P04AtanDown ^ 2) = (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) := pow_two q11EdgeS000G002082P04AtanDown
  have hBridge8 : (q11EdgeS000G002082P04AtanDown ^ 2) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P04AtanDown ^ 2)) = N3.frac (-2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G002082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G002082P04AtanH5_exact : hsum (-q11EdgeS000G002082P04AtanDown ^ 2) 5 1 = q11EdgeS000G002082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G002082P04AtanDown = N3.frac (1457375113) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1457375113 : Int) * (1457375113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2123942219991762769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P04AtanDown ^ 2) = (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) := pow_two q11EdgeS000G002082P04AtanDown
  have hBridge8 : (q11EdgeS000G002082P04AtanDown ^ 2) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P04AtanDown ^ 2)) = N3.frac (-2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2123942219991762769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P04AtanDown ^ 2)) * q11EdgeS000G002082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082P04AtanDown ^ 2)) * q11EdgeS000G002082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082P04AtanDown ^ 2)) * q11EdgeS000G002082P04AtanH6)) = q11EdgeS000G002082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P04AtanDown ^ 2) 5 0 q11EdgeS000G002082P04AtanH6 q11EdgeS000G002082P04AtanH5 q11EdgeS000G002082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_38d9314761721d3c : q11EdgeS000G002082P04AtanH4 = N3.frac (3324526888460250304577063) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G002082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P04AtanH4_exact : hsum (-q11EdgeS000G002082P04AtanDown ^ 2) 4 2 = q11EdgeS000G002082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G002082P04AtanDown = N3.frac (1457375113) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1457375113 : Int) * (1457375113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2123942219991762769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P04AtanDown ^ 2) = (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) := pow_two q11EdgeS000G002082P04AtanDown
  have hBridge8 : (q11EdgeS000G002082P04AtanDown ^ 2) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P04AtanDown ^ 2)) = N3.frac (-2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P04AtanH4 = N3.frac (3324526888460250304577063) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_38d9314761721d3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2123942219991762769 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2123942219991762769 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P04AtanDown ^ 2)) * q11EdgeS000G002082P04AtanH5) = N3.frac (-2123942219991762769) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2123942219991762769 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324526888460250304577063 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082P04AtanDown ^ 2)) * q11EdgeS000G002082P04AtanH5)) = N3.frac (3324526888460250304577063) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324526888460250304577063 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324526888460250304577063 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082P04AtanDown ^ 2)) * q11EdgeS000G002082P04AtanH5)) = q11EdgeS000G002082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P04AtanDown ^ 2) 4 1 q11EdgeS000G002082P04AtanH5 q11EdgeS000G002082P04AtanH4 q11EdgeS000G002082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4e11d3a7edf1892d : q11EdgeS000G002082P04AtanH3 = N3.frac (9042991953263822516384675910556768621452459237535) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G002082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P04AtanH3_exact : hsum (-q11EdgeS000G002082P04AtanDown ^ 2) 3 3 = q11EdgeS000G002082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G002082P04AtanDown = N3.frac (1457375113) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1457375113 : Int) * (1457375113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2123942219991762769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P04AtanDown ^ 2) = (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) := pow_two q11EdgeS000G002082P04AtanDown
  have hBridge8 : (q11EdgeS000G002082P04AtanDown ^ 2) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P04AtanDown ^ 2)) = N3.frac (-2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P04AtanH3 = N3.frac (9042991953263822516384675910556768621452459237535) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4e11d3a7edf1892d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P04AtanH4 = N3.frac (3324526888460250304577063) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_38d9314761721d3c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2123942219991762769 : Int) * (3324526888460250304577063 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7061103019898571517713125033223238374767447 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P04AtanDown ^ 2)) * q11EdgeS000G002082P04AtanH4) = N3.frac (-7061103019898571517713125033223238374767447) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7061103019898571517713125033223238374767447 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042991953263822516384675910556768621452459237535 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082P04AtanDown ^ 2)) * q11EdgeS000G002082P04AtanH4)) = N3.frac (9042991953263822516384675910556768621452459237535) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042991953263822516384675910556768621452459237535 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042991953263822516384675910556768621452459237535 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082P04AtanDown ^ 2)) * q11EdgeS000G002082P04AtanH4)) = q11EdgeS000G002082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P04AtanDown ^ 2) 3 2 q11EdgeS000G002082P04AtanH4 q11EdgeS000G002082P04AtanH3 q11EdgeS000G002082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d9689c4ab7500594 : q11EdgeS000G002082P04AtanH2 = N3.frac (19131544839341419904718005820833827364180866377434033125211689936669976437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G002082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P04AtanH2_exact : hsum (-q11EdgeS000G002082P04AtanDown ^ 2) 2 4 = q11EdgeS000G002082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G002082P04AtanDown = N3.frac (1457375113) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1457375113 : Int) * (1457375113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2123942219991762769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P04AtanDown ^ 2) = (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) := pow_two q11EdgeS000G002082P04AtanDown
  have hBridge8 : (q11EdgeS000G002082P04AtanDown ^ 2) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P04AtanDown ^ 2)) = N3.frac (-2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P04AtanH2 = N3.frac (19131544839341419904718005820833827364180866377434033125211689936669976437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d9689c4ab7500594
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P04AtanH3 = N3.frac (9042991953263822516384675910556768621452459237535) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4e11d3a7edf1892d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2123942219991762769 : Int) * (9042991953263822516384675910556768621452459237535 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-19206792404582810227485879617438002721538684455681139765442340334415 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P04AtanDown ^ 2)) * q11EdgeS000G002082P04AtanH3) = N3.frac (-19206792404582810227485879617438002721538684455681139765442340334415) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-19206792404582810227485879617438002721538684455681139765442340334415 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131544839341419904718005820833827364180866377434033125211689936669976437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082P04AtanDown ^ 2)) * q11EdgeS000G002082P04AtanH3)) = N3.frac (19131544839341419904718005820833827364180866377434033125211689936669976437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131544839341419904718005820833827364180866377434033125211689936669976437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131544839341419904718005820833827364180866377434033125211689936669976437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082P04AtanDown ^ 2)) * q11EdgeS000G002082P04AtanH3)) = q11EdgeS000G002082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P04AtanDown ^ 2) 2 3 q11EdgeS000G002082P04AtanH3 q11EdgeS000G002082P04AtanH2 q11EdgeS000G002082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_91ffa41a8b31e4cf : q11EdgeS000G002082P04AtanH1 = N3.frac (9636932125425475593037888187945565502993831624721337891690206744444279474955827315804737654296827) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G002082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P04AtanH1_exact : hsum (-q11EdgeS000G002082P04AtanDown ^ 2) 1 5 = q11EdgeS000G002082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G002082P04AtanDown = N3.frac (1457375113) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1457375113 : Int) * (1457375113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2123942219991762769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P04AtanDown ^ 2) = (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) := pow_two q11EdgeS000G002082P04AtanDown
  have hBridge8 : (q11EdgeS000G002082P04AtanDown ^ 2) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P04AtanDown ^ 2)) = N3.frac (-2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P04AtanH1 = N3.frac (9636932125425475593037888187945565502993831624721337891690206744444279474955827315804737654296827) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_91ffa41a8b31e4cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P04AtanH2 = N3.frac (19131544839341419904718005820833827364180866377434033125211689936669976437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d9689c4ab7500594
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2123942219991762769 : Int) * (19131544839341419904718005820833827364180866377434033125211689936669976437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-40634295817942767776150436593451561339169504966597719297384597375928468547040744173323874053 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P04AtanDown ^ 2)) * q11EdgeS000G002082P04AtanH2) = N3.frac (-40634295817942767776150436593451561339169504966597719297384597375928468547040744173323874053) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-40634295817942767776150436593451561339169504966597719297384597375928468547040744173323874053 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636932125425475593037888187945565502993831624721337891690206744444279474955827315804737654296827 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082P04AtanDown ^ 2)) * q11EdgeS000G002082P04AtanH2)) = N3.frac (9636932125425475593037888187945565502993831624721337891690206744444279474955827315804737654296827) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636932125425475593037888187945565502993831624721337891690206744444279474955827315804737654296827 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636932125425475593037888187945565502993831624721337891690206744444279474955827315804737654296827 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082P04AtanDown ^ 2)) * q11EdgeS000G002082P04AtanH2)) = q11EdgeS000G002082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P04AtanDown ^ 2) 1 4 q11EdgeS000G002082P04AtanH2 q11EdgeS000G002082P04AtanH1 q11EdgeS000G002082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ab7b5fd83a53110b : q11EdgeS000G002082P04AtanH0 = N3.frac (8737768425825427323993560348349681525247926152762068610030313166643237048996820478818453281497563304103575440031546082197) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G002082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P04AtanH0_exact : hsum (-q11EdgeS000G002082P04AtanDown ^ 2) 0 6 = q11EdgeS000G002082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G002082P04AtanDown = N3.frac (1457375113) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1457375113 : Int) * (1457375113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2123942219991762769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P04AtanDown ^ 2) = (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) := pow_two q11EdgeS000G002082P04AtanDown
  have hBridge8 : (q11EdgeS000G002082P04AtanDown ^ 2) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P04AtanDown ^ 2)) = N3.frac (-2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P04AtanH0 = N3.frac (8737768425825427323993560348349681525247926152762068610030313166643237048996820478818453281497563304103575440031546082197) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ab7b5fd83a53110b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P04AtanH1 = N3.frac (9636932125425475593037888187945565502993831624721337891690206744444279474955827315804737654296827) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_91ffa41a8b31e4cf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2123942219991762769 : Int) * (9636932125425475593037888187945565502993831624721337891690206744444279474955827315804737654296827 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-20468287012386121439584258166272166556827856348843053900378682294211050400946368774403185715588401702383098893433963 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P04AtanDown ^ 2)) * q11EdgeS000G002082P04AtanH1) = N3.frac (-20468287012386121439584258166272166556827856348843053900378682294211050400946368774403185715588401702383098893433963) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-20468287012386121439584258166272166556827856348843053900378682294211050400946368774403185715588401702383098893433963 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737768425825427323993560348349681525247926152762068610030313166643237048996820478818453281497563304103575440031546082197 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082P04AtanDown ^ 2)) * q11EdgeS000G002082P04AtanH1)) = N3.frac (8737768425825427323993560348349681525247926152762068610030313166643237048996820478818453281497563304103575440031546082197) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737768425825427323993560348349681525247926152762068610030313166643237048996820478818453281497563304103575440031546082197 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737768425825427323993560348349681525247926152762068610030313166643237048996820478818453281497563304103575440031546082197 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082P04AtanDown ^ 2)) * q11EdgeS000G002082P04AtanH1)) = q11EdgeS000G002082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P04AtanDown ^ 2) 0 5 q11EdgeS000G002082P04AtanH1 q11EdgeS000G002082P04AtanH0 q11EdgeS000G002082P04AtanH1_exact hBridge33
theorem q11EdgeS000G002082P04AtanP0_exact : (q11EdgeS000G002082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G002082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G002082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2f59eb7ae301b462 : q11EdgeS000G002082P04AtanP1 = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G002082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P04AtanP1_exact : (q11EdgeS000G002082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G002082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G002082P04AtanP1 = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f59eb7ae301b462
  have hBridge2 : q11EdgeS000G002082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082P04AtanDown = N3.frac (1457375113) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1457375113 : Int) * (1457375113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2123942219991762769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P04AtanDown ^ 2) = (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) := pow_two q11EdgeS000G002082P04AtanDown
  have hBridge10 : (q11EdgeS000G002082P04AtanDown ^ 2) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2123942219991762769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2123942219991762769 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P04AtanP0 * (q11EdgeS000G002082P04AtanDown ^ 2)) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2123942219991762769 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2123942219991762769 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P04AtanP0 * (q11EdgeS000G002082P04AtanDown ^ 2)) = q11EdgeS000G002082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P04AtanDown ^ 2) 0 q11EdgeS000G002082P04AtanP0 q11EdgeS000G002082P04AtanP1 q11EdgeS000G002082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f65dbbc562a35d70 : q11EdgeS000G002082P04AtanP2 = N3.frac (4511130553863537594606482211974547361) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G002082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P04AtanP2_exact : (q11EdgeS000G002082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G002082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G002082P04AtanP2 = N3.frac (4511130553863537594606482211974547361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f65dbbc562a35d70
  have hBridge2 : q11EdgeS000G002082P04AtanP1 = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f59eb7ae301b462
  have hBridge3 : q11EdgeS000G002082P04AtanDown = N3.frac (1457375113) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1457375113 : Int) * (1457375113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2123942219991762769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P04AtanDown ^ 2) = (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) := pow_two q11EdgeS000G002082P04AtanDown
  have hBridge10 : (q11EdgeS000G002082P04AtanDown ^ 2) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2123942219991762769 : Int) * (2123942219991762769 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4511130553863537594606482211974547361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P04AtanP1 * (q11EdgeS000G002082P04AtanDown ^ 2)) = N3.frac (4511130553863537594606482211974547361) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4511130553863537594606482211974547361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4511130553863537594606482211974547361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P04AtanP1 * (q11EdgeS000G002082P04AtanDown ^ 2)) = q11EdgeS000G002082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P04AtanDown ^ 2) 1 q11EdgeS000G002082P04AtanP1 q11EdgeS000G002082P04AtanP2 q11EdgeS000G002082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3e01abd5a6bcb590 : q11EdgeS000G002082P04AtanP3 = N3.frac (9581380643245592391298619954047772757340056107267002609) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G002082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P04AtanP3_exact : (q11EdgeS000G002082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G002082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G002082P04AtanP3 = N3.frac (9581380643245592391298619954047772757340056107267002609) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3e01abd5a6bcb590
  have hBridge2 : q11EdgeS000G002082P04AtanP2 = N3.frac (4511130553863537594606482211974547361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f65dbbc562a35d70
  have hBridge3 : q11EdgeS000G002082P04AtanDown = N3.frac (1457375113) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1457375113 : Int) * (1457375113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2123942219991762769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P04AtanDown ^ 2) = (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) := pow_two q11EdgeS000G002082P04AtanDown
  have hBridge10 : (q11EdgeS000G002082P04AtanDown ^ 2) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4511130553863537594606482211974547361 : Int) * (2123942219991762769 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (9581380643245592391298619954047772757340056107267002609 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P04AtanP2 * (q11EdgeS000G002082P04AtanDown ^ 2)) = N3.frac (9581380643245592391298619954047772757340056107267002609) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9581380643245592391298619954047772757340056107267002609 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (9581380643245592391298619954047772757340056107267002609 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P04AtanP2 * (q11EdgeS000G002082P04AtanDown ^ 2)) = q11EdgeS000G002082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P04AtanDown ^ 2) 2 q11EdgeS000G002082P04AtanP2 q11EdgeS000G002082P04AtanP3 q11EdgeS000G002082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6f08ebac963eb107 : q11EdgeS000G002082P04AtanP4 = N3.frac (20350298874001147463132557013877555333737659174155518666396732900832064321) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G002082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P04AtanP4_exact : (q11EdgeS000G002082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G002082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G002082P04AtanP4 = N3.frac (20350298874001147463132557013877555333737659174155518666396732900832064321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6f08ebac963eb107
  have hBridge2 : q11EdgeS000G002082P04AtanP3 = N3.frac (9581380643245592391298619954047772757340056107267002609) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3e01abd5a6bcb590
  have hBridge3 : q11EdgeS000G002082P04AtanDown = N3.frac (1457375113) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1457375113 : Int) * (1457375113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2123942219991762769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P04AtanDown ^ 2) = (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) := pow_two q11EdgeS000G002082P04AtanDown
  have hBridge10 : (q11EdgeS000G002082P04AtanDown ^ 2) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9581380643245592391298619954047772757340056107267002609 : Int) * (2123942219991762769 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (20350298874001147463132557013877555333737659174155518666396732900832064321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P04AtanP3 * (q11EdgeS000G002082P04AtanDown ^ 2)) = N3.frac (20350298874001147463132557013877555333737659174155518666396732900832064321) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20350298874001147463132557013877555333737659174155518666396732900832064321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (20350298874001147463132557013877555333737659174155518666396732900832064321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P04AtanP3 * (q11EdgeS000G002082P04AtanDown ^ 2)) = q11EdgeS000G002082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P04AtanDown ^ 2) 3 q11EdgeS000G002082P04AtanP3 q11EdgeS000G002082P04AtanP4 q11EdgeS000G002082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cb42661068e15334 : q11EdgeS000G002082P04AtanP5 = N3.frac (43222858967941867312648943952412778827967625094959959749541328040960372714578078813981064849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G002082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P04AtanP5_exact : (q11EdgeS000G002082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G002082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G002082P04AtanP5 = N3.frac (43222858967941867312648943952412778827967625094959959749541328040960372714578078813981064849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cb42661068e15334
  have hBridge2 : q11EdgeS000G002082P04AtanP4 = N3.frac (20350298874001147463132557013877555333737659174155518666396732900832064321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6f08ebac963eb107
  have hBridge3 : q11EdgeS000G002082P04AtanDown = N3.frac (1457375113) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1457375113 : Int) * (1457375113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2123942219991762769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P04AtanDown ^ 2) = (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) := pow_two q11EdgeS000G002082P04AtanDown
  have hBridge10 : (q11EdgeS000G002082P04AtanDown ^ 2) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20350298874001147463132557013877555333737659174155518666396732900832064321 : Int) * (2123942219991762769 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (43222858967941867312648943952412778827967625094959959749541328040960372714578078813981064849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P04AtanP4 * (q11EdgeS000G002082P04AtanDown ^ 2)) = N3.frac (43222858967941867312648943952412778827967625094959959749541328040960372714578078813981064849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43222858967941867312648943952412778827967625094959959749541328040960372714578078813981064849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (43222858967941867312648943952412778827967625094959959749541328040960372714578078813981064849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P04AtanP4 * (q11EdgeS000G002082P04AtanDown ^ 2)) = q11EdgeS000G002082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P04AtanDown ^ 2) 4 q11EdgeS000G002082P04AtanP4 q11EdgeS000G002082P04AtanP5 q11EdgeS000G002082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_21bc54656a0b81f7 : q11EdgeS000G002082P04AtanP6 = N3.frac (91802855030761321817173673343317533247000478665759089133122870136857950892308223027605833210622056719212806881) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G002082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P04AtanP6_exact : (q11EdgeS000G002082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G002082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G002082P04AtanP6 = N3.frac (91802855030761321817173673343317533247000478665759089133122870136857950892308223027605833210622056719212806881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_21bc54656a0b81f7
  have hBridge2 : q11EdgeS000G002082P04AtanP5 = N3.frac (43222858967941867312648943952412778827967625094959959749541328040960372714578078813981064849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cb42661068e15334
  have hBridge3 : q11EdgeS000G002082P04AtanDown = N3.frac (1457375113) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1457375113 : Int) * (1457375113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2123942219991762769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P04AtanDown ^ 2) = (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanDown) := pow_two q11EdgeS000G002082P04AtanDown
  have hBridge10 : (q11EdgeS000G002082P04AtanDown ^ 2) = N3.frac (2123942219991762769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43222858967941867312648943952412778827967625094959959749541328040960372714578078813981064849 : Int) * (2123942219991762769 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (91802855030761321817173673343317533247000478665759089133122870136857950892308223027605833210622056719212806881 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P04AtanP5 * (q11EdgeS000G002082P04AtanDown ^ 2)) = N3.frac (91802855030761321817173673343317533247000478665759089133122870136857950892308223027605833210622056719212806881) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91802855030761321817173673343317533247000478665759089133122870136857950892308223027605833210622056719212806881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (91802855030761321817173673343317533247000478665759089133122870136857950892308223027605833210622056719212806881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P04AtanP5 * (q11EdgeS000G002082P04AtanDown ^ 2)) = q11EdgeS000G002082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P04AtanDown ^ 2) 5 q11EdgeS000G002082P04AtanP5 q11EdgeS000G002082P04AtanP6 q11EdgeS000G002082P04AtanP5_exact hBridge19
def q11EdgeS000G002082P04AtanSeries : QI := ⟨((50032809853786509395552600003343868515424538721301009356552573134402280295648605670266886966950898432224717402922638542648810501255923765912329487986653647 : Rat) / (45045 * 2 ^ 507)), ((50032809870951934621258638829343824889590297111894945096704460448775794441375102518314017711501225249118171569108062937881672851325917429620745527592027697 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G002082P04AtanShifted : QI := ⟨((50032809853786509395552600003343868515424538721301009356552573134402280295648605670266886966950898432224717402922638542648810501255923765912329487986653647 : Rat) / (45045 * 2 ^ 507)), ((50032809870951934621258638829343824889590297111894945096704460448775794441375102518314017711501225249118171569108062937881672851325917429620745527592027697 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G002082P04AtanPositive : QI := ⟨((564508907366914446558840583893554042815782236189288540821068895677417262323666439300931960970770923321796954454577329595703348597281096738652650501347257629521573968069971 : Rat) / (859165191650390625 * 2 ^ 507)), ((564508907367241851063999465309548996946267809033269280913910521225424079575802334210611697160314483514376457914580809556352921816379122965436764165690431512373285192743597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G002082P04AtanValue : QI := ⟨((1724194082779 : Rat) / 1099511627776), ((1724194082781 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2e4e2b9bfdd6b21b : q11EdgeS000G002082P04AtanSeries.lo = N3.frac (50032809853786509395552600003343868515424538721301009356552573134402280295648605670266886966950898432224717402922638542648810501255923765912329487986653647) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9cf51ab336137ae : q11EdgeS000G002082P04AtanSeries.hi = N3.frac (50032809870951934621258638829343824889590297111894945096704460448775794441375102518314017711501225249118171569108062937881672851325917429620745527592027697) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P04AtanSeries_exact : atser q11EdgeS000G002082P04AtanRatio = q11EdgeS000G002082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G002082P04AtanRatio q11EdgeS000G002082P04AtanDown q11EdgeS000G002082P04AtanUp q11EdgeS000G002082P04AtanH0 q11EdgeS000G002082P04AtanP6 q11EdgeS000G002082P04AtanSeries
    q11EdgeS000G002082P04AtanDown_exact q11EdgeS000G002082P04AtanUp_exact q11EdgeS000G002082P04AtanH0_exact q11EdgeS000G002082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P04AtanDown = N3.frac (1457375113) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G002082P04AtanUp = N3.frac (2914750227) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G002082P04AtanH0 = N3.frac (8737768425825427323993560348349681525247926152762068610030313166643237048996820478818453281497563304103575440031546082197) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ab7b5fd83a53110b
  have hBridge7 : q11EdgeS000G002082P04AtanP6 = N3.frac (91802855030761321817173673343317533247000478665759089133122870136857950892308223027605833210622056719212806881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_21bc54656a0b81f7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (1457375113 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1457375113 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G002082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1457375113 : Int) * (8737768425825427323993560348349681525247926152762068610030313166643237048996820478818453281497563304103575440031546082197 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (12734206246955164264578402623948436476372208729897275002656680584662075424967527781958757457607732129542601620619999195106560163261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanH0) = N3.frac (12734206246955164264578402623948436476372208729897275002656680584662075424967527781958757457607732129542601620619999195106560163261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1457375113 : Int) * (91802855030761321817173673343317533247000478665759089133122870136857950892308223027605833210622056719212806881 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (133791196224178399859332847529342477810728579506564741756162014908587681646626147365686253294789472711455173699244552553 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanP6) = N3.frac (133791196224178399859332847529342477810728579506564741756162014908587681646626147365686253294789472711455173699244552553) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (133791196224178399859332847529342477810728579506564741756162014908587681646626147365686253294789472711455173699244552553 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (133791196224178399859332847529342477810728579506564741756162014908587681646626147365686253294789472711455173699244552553 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanP6) / (13 : Rat)) = N3.frac (133791196224178399859332847529342477810728579506564741756162014908587681646626147365686253294789472711455173699244552553) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((12734206246955164264578402623948436476372208729897275002656680584662075424967527781958757457607732129542601620619999195106560163261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (133791196224178399859332847529342477810728579506564741756162014908587681646626147365686253294789472711455173699244552553 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (50032809853786509395552600003343868515424538721301009356552573134402280295648605670266886966950898432224717402922638542648810501255923765912329487986653647 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanH0) - ((q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanP6) / (13 : Rat))) = N3.frac (50032809853786509395552600003343868515424538721301009356552573134402280295648605670266886966950898432224717402922638542648810501255923765912329487986653647) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((12734206246955164264578402623948436476372208729897275002656680584662075424967527781958757457607732129542601620619999195106560163261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (133791196224178399859332847529342477810728579506564741756162014908587681646626147365686253294789472711455173699244552553 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (50032809853786509395552600003344795688414372277612034533185951477773508644704586163927257169714214944858528522123882748384143392301814150266065252735845937 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanH0) + ((q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanP6) / (13 : Rat))) = N3.frac (50032809853786509395552600003344795688414372277612034533185951477773508644704586163927257169714214944858528522123882748384143392301814150266065252735845937) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2914750227 : Int) * 549755813888 - (1457375113 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G002082P04AtanUp - q11EdgeS000G002082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((50032809853786509395552600003344795688414372277612034533185951477773508644704586163927257169714214944858528522123882748384143392301814150266065252735845937 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (50032809870951934621258638829343824889590297111894945096704460448775794441375102518314017711501225249118171569108062937881672851325917429620745527592027697 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanH0) + ((q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G002082P04AtanUp - q11EdgeS000G002082P04AtanDown)) = N3.frac (50032809870951934621258638829343824889590297111894945096704460448775794441375102518314017711501225249118171569108062937881672851325917429620745527592027697) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G002082P04AtanSeries.lo = N3.frac (50032809853786509395552600003343868515424538721301009356552573134402280295648605670266886966950898432224717402922638542648810501255923765912329487986653647) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e4e2b9bfdd6b21b
  have hBridge52 : q11EdgeS000G002082P04AtanSeries.hi = N3.frac (50032809870951934621258638829343824889590297111894945096704460448775794441375102518314017711501225249118171569108062937881672851325917429620745527592027697) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9cf51ab336137ae
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (50032809853786509395552600003343868515424538721301009356552573134402280295648605670266886966950898432224717402922638542648810501255923765912329487986653647 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (50032809853786509395552600003343868515424538721301009356552573134402280295648605670266886966950898432224717402922638542648810501255923765912329487986653647 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanH0) - ((q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanP6) / (13 : Rat))) = q11EdgeS000G002082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (50032809870951934621258638829343824889590297111894945096704460448775794441375102518314017711501225249118171569108062937881672851325917429620745527592027697 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (50032809870951934621258638829343824889590297111894945096704460448775794441375102518314017711501225249118171569108062937881672851325917429620745527592027697 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanH0) + ((q11EdgeS000G002082P04AtanDown * q11EdgeS000G002082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G002082P04AtanUp - q11EdgeS000G002082P04AtanDown)) = q11EdgeS000G002082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_57ac50f33196bfb8 : q11EdgeS000G002082P04AtanShifted.lo = N3.frac (50032809853786509395552600003343868515424538721301009356552573134402280295648605670266886966950898432224717402922638542648810501255923765912329487986653647) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93d53c5f4c360f48 : q11EdgeS000G002082P04AtanShifted.hi = N3.frac (50032809870951934621258638829343824889590297111894945096704460448775794441375102518314017711501225249118171569108062937881672851325917429620745527592027697) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P04AtanShifted_exact : atanS q11EdgeS000G002082P04AtanReduced = q11EdgeS000G002082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G002082P04AtanReduced q11EdgeS000G002082P04AtanRatio q11EdgeS000G002082P04AtanIndex q11EdgeS000G002082P04AtanSeries q11EdgeS000G002082P04AtanShifted
    q11EdgeS000G002082P04AtanIndex_exact q11EdgeS000G002082P04AtanRatio_exact q11EdgeS000G002082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P04AtanSeries.lo = N3.frac (50032809853786509395552600003343868515424538721301009356552573134402280295648605670266886966950898432224717402922638542648810501255923765912329487986653647) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e4e2b9bfdd6b21b
  have hBridge5 : q11EdgeS000G002082P04AtanSeries.hi = N3.frac (50032809870951934621258638829343824889590297111894945096704460448775794441375102518314017711501225249118171569108062937881672851325917429620745527592027697) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9cf51ab336137ae
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (50032809853786509395552600003343868515424538721301009356552573134402280295648605670266886966950898432224717402922638542648810501255923765912329487986653647 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (50032809853786509395552600003343868515424538721301009356552573134402280295648605670266886966950898432224717402922638542648810501255923765912329487986653647 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G002082P04AtanSeries.lo) = N3.frac (50032809853786509395552600003343868515424538721301009356552573134402280295648605670266886966950898432224717402922638542648810501255923765912329487986653647) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (50032809870951934621258638829343824889590297111894945096704460448775794441375102518314017711501225249118171569108062937881672851325917429620745527592027697 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (50032809870951934621258638829343824889590297111894945096704460448775794441375102518314017711501225249118171569108062937881672851325917429620745527592027697 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G002082P04AtanSeries.hi) = N3.frac (50032809870951934621258638829343824889590297111894945096704460448775794441375102518314017711501225249118171569108062937881672851325917429620745527592027697) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G002082P04AtanShifted.lo = N3.frac (50032809853786509395552600003343868515424538721301009356552573134402280295648605670266886966950898432224717402922638542648810501255923765912329487986653647) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_57ac50f33196bfb8
  have hBridge17 : q11EdgeS000G002082P04AtanShifted.hi = N3.frac (50032809870951934621258638829343824889590297111894945096704460448775794441375102518314017711501225249118171569108062937881672851325917429620745527592027697) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_93d53c5f4c360f48
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (50032809853786509395552600003343868515424538721301009356552573134402280295648605670266886966950898432224717402922638542648810501255923765912329487986653647 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (50032809853786509395552600003343868515424538721301009356552573134402280295648605670266886966950898432224717402922638542648810501255923765912329487986653647 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G002082P04AtanSeries.lo) = q11EdgeS000G002082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (50032809870951934621258638829343824889590297111894945096704460448775794441375102518314017711501225249118171569108062937881672851325917429620745527592027697 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (50032809870951934621258638829343824889590297111894945096704460448775794441375102518314017711501225249118171569108062937881672851325917429620745527592027697 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G002082P04AtanSeries.hi) = q11EdgeS000G002082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G002082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_806fa35627c323c1 : q11EdgeS000G002082P04AtanPositive.lo = N3.frac (564508907366914446558840583893554042815782236189288540821068895677417262323666439300931960970770923321796954454577329595703348597281096738652650501347257629521573968069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec0139d2877b7b06 : q11EdgeS000G002082P04AtanPositive.hi = N3.frac (564508907367241851063999465309548996946267809033269280913910521225424079575802334210611697160314483514376457914580809556352921816379122965436764165690431512373285192743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P04AtanPositive_exact : atanP q11EdgeS000G002082P04AtanMagnitude = q11EdgeS000G002082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G002082P04AtanMagnitude q11EdgeS000G002082P04AtanReduced q11EdgeS000G002082P04AtanShifted q11EdgeS000G002082P04AtanPositive
    q11EdgeS000G002082P04AtanReduced_exact q11EdgeS000G002082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P04AtanMagnitude = N3.frac (2070495862768703985379) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (1 : Int) * 5488780775000000000 < (2070495862768703985379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2065007081993703985378 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G002082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G002082P04AtanShifted.lo = N3.frac (50032809853786509395552600003343868515424538721301009356552573134402280295648605670266886966950898432224717402922638542648810501255923765912329487986653647) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_57ac50f33196bfb8
  have hBridge24 : q11EdgeS000G002082P04AtanShifted.hi = N3.frac (50032809870951934621258638829343824889590297111894945096704460448775794441375102518314017711501225249118171569108062937881672851325917429620745527592027697) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_93d53c5f4c360f48
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (50032809870951934621258638829343824889590297111894945096704460448775794441375102518314017711501225249118171569108062937881672851325917429620745527592027697 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564508907366914446558840583893554042815782236189288540821068895677417262323666439300931960970770923321796954454577329595703348597281096738652650501347257629521573968069971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082P04AtanShifted.hi) = N3.frac (564508907366914446558840583893554042815782236189288540821068895677417262323666439300931960970770923321796954454577329595703348597281096738652650501347257629521573968069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (50032809853786509395552600003343868515424538721301009356552573134402280295648605670266886966950898432224717402922638542648810501255923765912329487986653647 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564508907367241851063999465309548996946267809033269280913910521225424079575802334210611697160314483514376457914580809556352921816379122965436764165690431512373285192743597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082P04AtanShifted.lo) = N3.frac (564508907367241851063999465309548996946267809033269280913910521225424079575802334210611697160314483514376457914580809556352921816379122965436764165690431512373285192743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G002082P04AtanPositive.lo = N3.frac (564508907366914446558840583893554042815782236189288540821068895677417262323666439300931960970770923321796954454577329595703348597281096738652650501347257629521573968069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_806fa35627c323c1
  have hBridge46 : q11EdgeS000G002082P04AtanPositive.hi = N3.frac (564508907367241851063999465309548996946267809033269280913910521225424079575802334210611697160314483514376457914580809556352921816379122965436764165690431512373285192743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec0139d2877b7b06
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (564508907366914446558840583893554042815782236189288540821068895677417262323666439300931960970770923321796954454577329595703348597281096738652650501347257629521573968069971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564508907366914446558840583893554042815782236189288540821068895677417262323666439300931960970770923321796954454577329595703348597281096738652650501347257629521573968069971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082P04AtanShifted.hi) = q11EdgeS000G002082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (564508907367241851063999465309548996946267809033269280913910521225424079575802334210611697160314483514376457914580809556352921816379122965436764165690431512373285192743597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564508907367241851063999465309548996946267809033269280913910521225424079575802334210611697160314483514376457914580809556352921816379122965436764165690431512373285192743597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082P04AtanShifted.lo) = q11EdgeS000G002082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G002082P04AtanValue_exact : atanI q11EdgeS000G002082P04AtanArgument = q11EdgeS000G002082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G002082P04AtanArgument q11EdgeS000G002082P04AtanMagnitude q11EdgeS000G002082P04AtanPositive q11EdgeS000G002082P04AtanValue
    q11EdgeS000G002082P04AtanMagnitude_exact q11EdgeS000G002082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P04AtanArgument = N3.frac (2070495862768703985379) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (0 : Int) * 5488780775000000000 ≤ (2070495862768703985379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2070495862768703985379 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G002082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082P04AtanPositive.lo = N3.frac (564508907366914446558840583893554042815782236189288540821068895677417262323666439300931960970770923321796954454577329595703348597281096738652650501347257629521573968069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_806fa35627c323c1
  have hBridge10 : q11EdgeS000G002082P04AtanPositive.hi = N3.frac (564508907367241851063999465309548996946267809033269280913910521225424079575802334210611697160314483514376457914580809556352921816379122965436764165690431512373285192743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec0139d2877b7b06
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1724194082779 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (564508907366914446558840583893554042815782236189288540821068895677417262323666439300931960970770923321796954454577329595703348597281096738652650501347257629521573968069971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 225474657006556502502259548311795038120794228055084109700717350818278433423638128802453249704482344884003058087171818514750136176117689273028491695320145742201263275114496 rfl
  have hInt13 : (564508907366914446558840583893554042815782236189288540821068895677417262323666439300931960970770923321796954454577329595703348597281096738652650501347257629521573968069971 : Int) * 1099511627776 < ((1724194082779 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 134510401422842204857955612561249893059866516485955571554836505812313233712710907634843872631504844468686616440479410485763026228934575204723421208155054257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G002082P04AtanPositive.lo) = N3.frac (1724194082779) 1099511627776 := root129_rdn_cert (1724194082779 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1724194082781 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (564508907367241851063999465309548996946267809033269280913910521225424079575802334210611697160314483514376457914580809556352921816379122965436764165690431512373285192743597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 225474658985595290346012206051397009909218706587525500104007163428583991187728328972451665169821041133563745717929265964404080891205569614643784600340287210190240871350271 rfl
  have hInt17 : (564508907367241851063999465309548996946267809033269280913910521225424079575802334210611697160314483514376457914580809556352921816379122965436764165690431512373285192743597 : Int) * 1099511627776 ≤ (1724194082781 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 134510399443803417014202954821647921271442037953514181151546693202007675948620707464845457166166148219125928809721963036109081513846694863108128303134912789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G002082P04AtanPositive.hi) = N3.frac (1724194082781) 1099511627776 := root129_rup_cert (1724194082781 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G002082P04AtanValue.lo = N3.frac (1724194082779) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G002082P04AtanValue.hi = N3.frac (1724194082781) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724194082779 : Int) * 1099511627776 = (1724194082779 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G002082P04AtanPositive.lo) = q11EdgeS000G002082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724194082781 : Int) * 1099511627776 = (1724194082781 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G002082P04AtanPositive.hi) = q11EdgeS000G002082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G002082P04 : EV := ⟨⟨((-447290456831 : Rat) / 549755813888), ((-447290456215 : Rat) / 549755813888)⟩, ⟨((1109724796091 : Rat) / 2199023255552), ((1109724797577 : Rat) / 2199023255552)⟩, ⟨((1724194082779 : Rat) / 1099511627776), ((1724194082781 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G002082P04AtU_exact : edge q11EdgeS000G002082P04U q11EdgeS000G002082Y = q11EdgeS000G002082P04 := by
  refine q11Edge082_exact q11EdgeS000G002082P04U q11EdgeS000G002082Y q11EdgeS000G002082P04LogArgument q11EdgeS000G002082P04AtanArgument q11EdgeS000G002082P04LogValue q11EdgeS000G002082P04AtanValue q11EdgeS000G002082P04
    q11EdgeS000G002082P04LogArgument_exact q11EdgeS000G002082P04AtanArgument_exact q11EdgeS000G002082P04LogValue_exact q11EdgeS000G002082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P04U = N3.frac (2070495862768703985379) (1250004595902350605000) := rfl
  have hBridge5 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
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
  have hInt17 : 0 < (1250004595902350605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250004595902350604999 rfl
  have hInt18 : (0 : Int) * 1250004595902350605000 ≤ (2070495862768703985379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2070495862768703985379 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G002082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000919180470121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000919180470120 rfl
  have hInt22 : (0 : Int) * 250000919180470121 ≤ (1097756155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097756155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G002082P04LogValue.lo = N3.frac (1109724796091) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G002082P04LogValue.hi = N3.frac (1109724797577) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1109724796091 : Int) * (2199023255552 : Int) = (1109724796091 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P04LogValue.lo) = N3.frac (1109724796091) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1109724797577 : Int) * (2199023255552 : Int) = (1109724797577 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P04LogValue.hi) = N3.frac (1109724797577) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G002082P04AtanValue.lo = N3.frac (1724194082779) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G002082P04AtanValue.hi = N3.frac (1724194082781) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1109724796091 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089298459461 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1089298459461) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2070495862768703985379 : Int) * (-1089298459461 : Int) * (2748789175936149226496416808960000 : Int) = (-2255387953634323317436875768220719 : Int) * 1250004595902350605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2255387953634323317436875768220719) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1097756155000000 : Int) * (1724194082779 : Int) * (4294983087400233166400651264 : Int) = (29574135418519168042890625 : Int) * 250000919180470121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G002082Y * q11EdgeS000G002082P04AtanValue.lo) = N3.frac (29574135418519168042890625) (4294983087400233166400651264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2255387953634323317436875768220719 : Int) * 4294983087400233166400651264 + (29574135418519168042890625 : Int) * 2748789175936149226496416808960000) * (2748789175936149226496416808960000 : Int) = (-2236460506966471049889425768220719 : Int) * 2748789175936149226496416808960000 * 4294983087400233166400651264 := rfl
  have hBridge57 : ((q11EdgeS000G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P04AtanValue.lo)) = N3.frac (-2236460506966471049889425768220719) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1109724797577 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089298457975 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1089298457975) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (109951567037445969059856672358400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2070495862768703985379 : Int) * (-1089298457975 : Int) * (109951567037445969059856672358400 : Int) = (-90215518022302658614503265837901 : Int) * 1250004595902350605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P04LogValue.hi) - (1 : Rat))) = N3.frac (-90215518022302658614503265837901) (109951567037445969059856672358400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1097756155000000 : Int) * (1724194082781 : Int) * (4294983087400233166400651264 : Int) = (29574135418553472922734375 : Int) * 250000919180470121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G002082Y * q11EdgeS000G002082P04AtanValue.hi) = N3.frac (29574135418553472922734375) (4294983087400233166400651264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (109951567037445969059856672358400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (109951567037445969059856672358400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-90215518022302658614503265837901 : Int) * 4294983087400233166400651264 + (29574135418553472922734375 : Int) * 109951567037445969059856672358400) * (109951567037445969059856672358400 : Int) = (-89458420155587689707681265837901 : Int) * 109951567037445969059856672358400 * 4294983087400233166400651264 := rfl
  have hBridge77 : ((q11EdgeS000G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P04AtanValue.hi)) = N3.frac (-89458420155587689707681265837901) (109951567037445969059856672358400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748789175936149226496416808960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-894580913662 : Int) * 2748789175936149226496416808960000 ≤ (-2236460506966471049889425768220719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1733667294836896902329269072429056 rfl
  have hInt80 : (-2236460506966471049889425768220719 : Int) * 1099511627776 < ((-894580913662 : Int)+1) * 2748789175936149226496416808960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1015121881099252324167147736530943 rfl
  have hBridge81 : (rdn ((q11EdgeS000G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P04AtanValue.lo))) = N3.frac (-894580913662) 1099511627776 := root129_rdn_cert (-894580913662 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (109951567037445969059856672358400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-894580912430 : Int)-1) * 109951567037445969059856672358400 < (-89458420155587689707681265837901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37130653029747000450179582132223 rfl
  have hInt84 : (-89458420155587689707681265837901 : Int) * 1099511627776 ≤ (-894580912430 : Int) * 109951567037445969059856672358400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72820914007698968609677090226176 rfl
  have hBridge85 : (rup ((q11EdgeS000G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P04AtanValue.hi))) = N3.frac (-894580912430) 1099511627776 := root129_rup_cert (-894580912430 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G002082P04.g.lo = N3.frac (-447290456831) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-894580913662 : Int) * 549755813888 = (-447290456831 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P04AtanValue.lo))) = q11EdgeS000G002082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G002082P04.g.hi = N3.frac (-447290456215) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-894580912430 : Int) * 549755813888 = (-447290456215 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P04AtanValue.hi))) = q11EdgeS000G002082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G002082P04.l.lo = N3.frac (1109724796091) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1109724796091 : Int) * 2199023255552 = (1109724796091 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P04LogValue.lo) = q11EdgeS000G002082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G002082P04.l.hi = N3.frac (1109724797577) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1109724797577 : Int) * 2199023255552 = (1109724797577 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P04LogValue.hi) = q11EdgeS000G002082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G002082P04.a.lo = N3.frac (1724194082779) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1724194082779 : Int) * 1099511627776 = (1724194082779 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G002082P04AtanValue.lo = q11EdgeS000G002082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G002082P04.a.hi = N3.frac (1724194082781) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1724194082781 : Int) * 1099511627776 = (1724194082781 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G002082P04AtanValue.hi = q11EdgeS000G002082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G002082P04_exact : edge (q11EdgeS000G002082X - pinnedEdge 4) q11EdgeS000G002082Y = q11EdgeS000G002082P04 := by
  rw [q11EdgeS000G002082P04U_exact]
  exact q11EdgeS000G002082P04AtU_exact

end Li2Lean.P0.Q11Data
end
