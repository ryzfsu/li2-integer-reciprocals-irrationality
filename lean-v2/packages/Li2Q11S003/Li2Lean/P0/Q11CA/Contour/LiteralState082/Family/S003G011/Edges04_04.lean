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
def q11EdgeS003G011082P04U : Rat := ((32141344688280548611 : Rat) / 19764773452254445000)
def q11EdgeS003G011082P04LogArgument : Rat := ((1056984404307726155007125589259134029321 : Rat) / 390646269618942091866053022258025000000)
def q11EdgeS003G011082P04AtanArgument : Rat := ((32141344688280548611 : Rat) / 4890640646875000000)
theorem q11EdgeS003G011082P04U_exact : q11EdgeS003G011082X - pinnedEdge 4 = q11EdgeS003G011082P04U := by
  have hBridge1 : q11EdgeS003G011082X = N3.frac (46964924777471382361) (19764773452254445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46964924777471382361 : Int) * 32 - (24 : Int) * 19764773452254445000) * (19764773452254445000 : Int) = (32141344688280548611 : Int) * 19764773452254445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G011082X - pinnedEdge 4) = N3.frac (32141344688280548611) (19764773452254445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G011082P04U = N3.frac (32141344688280548611) (19764773452254445000) := rfl
  have hInt9 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32141344688280548611 : Int) * 19764773452254445000 = (32141344688280548611 : Int) * 19764773452254445000 := rfl
  have hBridge12 : (q11EdgeS003G011082X - pinnedEdge 4) = q11EdgeS003G011082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G011082P04LogArgument_exact : q11EdgeS003G011082P04U ^ 2 + q11EdgeS003G011082Y ^ 2 = q11EdgeS003G011082P04LogArgument := by
  have hBridge1 : q11EdgeS003G011082P04U = N3.frac (32141344688280548611) (19764773452254445000) := rfl
  have hInt2 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32141344688280548611 : Int) * (32141344688280548611 : Int) * (390646269618942091866053022258025000000 : Int) = (1033066038370860236559859964259134029321 : Int) * 19764773452254445000 * 19764773452254445000 := rfl
  have hBridge6 : (q11EdgeS003G011082P04U * q11EdgeS003G011082P04U) = N3.frac (1033066038370860236559859964259134029321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P04U ^ 2) = (q11EdgeS003G011082P04U * q11EdgeS003G011082P04U) := pow_two q11EdgeS003G011082P04U
  have hBridge8 : (q11EdgeS003G011082P04U ^ 2) = N3.frac (1033066038370860236559859964259134029321) (390646269618942091866053022258025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1033066038370860236559859964259134029321 : Int) * 15625850784757683674642120890321 + (956734637474636737890625000000 : Int) * 390646269618942091866053022258025000000) * (390646269618942091866053022258025000000 : Int) = (1056984404307726155007125589259134029321 : Int) * 390646269618942091866053022258025000000 * 15625850784757683674642120890321 := rfl
  have hBridge21 : ((q11EdgeS003G011082P04U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = N3.frac (1056984404307726155007125589259134029321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G011082P04LogArgument = N3.frac (1056984404307726155007125589259134029321) (390646269618942091866053022258025000000) := rfl
  have hInt23 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1056984404307726155007125589259134029321 : Int) * 390646269618942091866053022258025000000 = (1056984404307726155007125589259134029321 : Int) * 390646269618942091866053022258025000000 := rfl
  have hBridge26 : ((q11EdgeS003G011082P04U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = q11EdgeS003G011082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G011082P04AtanArgument_exact : q11EdgeS003G011082P04U / q11EdgeS003G011082Y = q11EdgeS003G011082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G011082P04U = N3.frac (32141344688280548611) (19764773452254445000) := rfl
  have hBridge2 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (978128129375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32141344688280548611 : Int) * 3952954690450889 * (4890640646875000000 : Int) = (32141344688280548611 : Int) * 19764773452254445000 * (978128129375000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G011082P04U / q11EdgeS003G011082Y) = N3.frac (32141344688280548611) (4890640646875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G011082P04AtanArgument = N3.frac (32141344688280548611) (4890640646875000000) := rfl
  have hInt10 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32141344688280548611 : Int) * 4890640646875000000 = (32141344688280548611 : Int) * 4890640646875000000 := rfl
  have hBridge13 : (q11EdgeS003G011082P04U / q11EdgeS003G011082Y) = q11EdgeS003G011082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G011082P04LogK : Int := 2
def q11EdgeS003G011082P04LogDown : Rat := ((46484134645 : Rat) / 68719476736)
def q11EdgeS003G011082P04LogUp : Rat := ((743746154321 : Rat) / 1099511627776)
def q11EdgeS003G011082P04LogY : Rat := ((-22235342091 : Rat) / 115203611381)
theorem q11EdgeS003G011082P04LogK_exact : logRed q11EdgeS003G011082P04LogArgument = q11EdgeS003G011082P04LogK := by
  have hBridge1 : q11EdgeS003G011082P04LogArgument = N3.frac (1056984404307726155007125589259134029321) (390646269618942091866053022258025000000) := rfl
  have hInt2 : (390646269618942091866053022258025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (146048786948205393741561586897183625081 : Int) * 1056984404307726155007125589259134029321 + (-395168985545151002250156105067728665397 : Int) * 390646269618942091866053022258025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G011082P04LogArgument.num = (1056984404307726155007125589259134029321 : Int) ∧ q11EdgeS003G011082P04LogArgument.den = (390646269618942091866053022258025000000 : Nat) := N3.canonical hInt2 (146048786948205393741561586897183625081) (-395168985545151002250156105067728665397) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1056984404307726155007125589259134029321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1056984404307726155007125589259134029321 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1056984404307726155007125589259134029321 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 390646269618942091866053022258025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390646269618942091866053022258025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390646269618942091866053022258025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (781292539237884183732106044516050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1056984404307726155007125589259134029321 : Int) * 1 * (781292539237884183732106044516050000000 : Int) = (1056984404307726155007125589259134029321 : Int) * 390646269618942091866053022258025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G011082P04LogArgument / pow2z (1 : Int)) = N3.frac (1056984404307726155007125589259134029321) (781292539237884183732106044516050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (781292539237884183732106044516050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781292539237884183732106044516049999999 rfl
  have hInt41 : (4 : Int) * 781292539237884183732106044516050000000 < (1056984404307726155007125589259134029321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45783055971641730092952589713202087962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G011082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G011082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G011082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1056984404307726155007125589259134029321 : Int) - (Nat.log2 390646269618942091866053022258025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G011082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G011082P04LogDown_exact : rdn (q11EdgeS003G011082P04LogArgument / pow2z q11EdgeS003G011082P04LogK) = q11EdgeS003G011082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G011082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G011082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P04LogArgument = N3.frac (1056984404307726155007125589259134029321) (390646269618942091866053022258025000000) := rfl
  have hInt10 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1562585078475768367464212089032100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1056984404307726155007125589259134029321 : Int) * 1 * (1562585078475768367464212089032100000000 : Int) = (1056984404307726155007125589259134029321 : Int) * 390646269618942091866053022258025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P04LogArgument / pow2z q11EdgeS003G011082P04LogK) = N3.frac (1056984404307726155007125589259134029321) (1562585078475768367464212089032100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1562585078475768367464212089032100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (743746154320 : Int) * 1562585078475768367464212089032100000000 ≤ (1056984404307726155007125589259134029321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65560496521998078695812421214422020096 rfl
  have hInt18 : (1056984404307726155007125589259134029321 : Int) * 1099511627776 < ((743746154320 : Int)+1) * 1562585078475768367464212089032100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1497024581953770288768399667817677979903 rfl
  have hBridge19 : (rdn (q11EdgeS003G011082P04LogArgument / pow2z q11EdgeS003G011082P04LogK)) = N3.frac (743746154320) 1099511627776 := root129_rdn_cert (743746154320 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082P04LogDown = N3.frac (46484134645) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (743746154320 : Int) * 68719476736 = (46484134645 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G011082P04LogArgument / pow2z q11EdgeS003G011082P04LogK)) = q11EdgeS003G011082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082P04LogUp_exact : rup (q11EdgeS003G011082P04LogArgument / pow2z q11EdgeS003G011082P04LogK) = q11EdgeS003G011082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G011082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G011082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P04LogArgument = N3.frac (1056984404307726155007125589259134029321) (390646269618942091866053022258025000000) := rfl
  have hInt10 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1562585078475768367464212089032100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1056984404307726155007125589259134029321 : Int) * 1 * (1562585078475768367464212089032100000000 : Int) = (1056984404307726155007125589259134029321 : Int) * 390646269618942091866053022258025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P04LogArgument / pow2z q11EdgeS003G011082P04LogK) = N3.frac (1056984404307726155007125589259134029321) (1562585078475768367464212089032100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1562585078475768367464212089032100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((743746154321 : Int)-1) * 1562585078475768367464212089032100000000 < (1056984404307726155007125589259134029321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65560496521998078695812421214422020095 rfl
  have hInt18 : (1056984404307726155007125589259134029321 : Int) * 1099511627776 ≤ (743746154321 : Int) * 1562585078475768367464212089032100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1497024581953770288768399667817677979904 rfl
  have hBridge19 : (rup (q11EdgeS003G011082P04LogArgument / pow2z q11EdgeS003G011082P04LogK)) = N3.frac (743746154321) 1099511627776 := root129_rup_cert (743746154321 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082P04LogUp = N3.frac (743746154321) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (743746154321 : Int) * 1099511627776 = (743746154321 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G011082P04LogArgument / pow2z q11EdgeS003G011082P04LogK)) = q11EdgeS003G011082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082P04LogY_exact : logCoordinate q11EdgeS003G011082P04LogDown = q11EdgeS003G011082P04LogY := by
  have hBridge1 : q11EdgeS003G011082P04LogDown = N3.frac (46484134645) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46484134645 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-22235342091 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS003G011082P04LogDown - (1 : Rat)) = N3.frac (-22235342091) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((46484134645 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (115203611381 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS003G011082P04LogDown + (1 : Rat)) = N3.frac (115203611381) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-22235342091 : Int) * 68719476736 * (115203611381 : Int) = (-22235342091 : Int) * 68719476736 * (115203611381 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G011082P04LogDown - (1 : Rat)) / (q11EdgeS003G011082P04LogDown + (1 : Rat))) = N3.frac (-22235342091) (115203611381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G011082P04LogDown = ((q11EdgeS003G011082P04LogDown - (1 : Rat)) / (q11EdgeS003G011082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G011082P04LogDown = N3.frac (-22235342091) (115203611381) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G011082P04LogY = N3.frac (-22235342091) (115203611381) := rfl
  have hInt23 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-22235342091 : Int) * 115203611381 = (-22235342091 : Int) * 115203611381 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G011082P04LogDown = q11EdgeS003G011082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G011082P04LogH0 : Rat := ((160547524455497934324747325495823771917686449839138424357886744275055352183626330560512911726139706481044923874092 : Rat) / 158533725054244812477010952488515834109746189017836158404496452428260815497208153003745475179889995490309685943385)
def q11EdgeS003G011082P04LogH1 : Rat := ((12219398581821440998081386200847722929581322198055719412637243963409231942578465722565680641 : Rat) / 35835274215050056960364297934926119930049625678128613305177040253024151176962414650078408355)
def q11EdgeS003G011082P04LogH2 : Rat := ((184938906203628594814136516182422824390535400436139816891874891748192 : Rat) / 900030631497377006105155118949570580988162950485536754691084636598185)
def q11EdgeS003G011082P04LogH3 : Rat := ((1995418998460961911452881800811055482006865031 : Rat) / 13562979305346482724286784045480960449528233917)
def q11EdgeS003G011082P04LogH4 : Rat := ((150440286768603366269300 : Rat) / 1313915335447222799988939)
def q11EdgeS003G011082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082P04LogP1 : Rat := ((494410437903796252281 : Rat) / 13271872075224472727161)
def q11EdgeS003G011082P04LogP2 : Rat := ((244441681108223569915270579231180997702961 : Rat) / 176142588381123152263464727863389096747119921)
def q11EdgeS003G011082P04LogP3 : Rat := ((120854518598656934782388761309823651321618404225475621456704041 : Rat) / 2337741899993187028844558750518365145423799871391004557639180874281)
def q11EdgeS003G011082P04LogP4 : Rat := ((59751735463014463719531876999432600595449451553854054871836222667774459158388167521 : Rat) / 31026211441601780918064327216386251021687987600111353510975792426860736949751008355046241)
def q11EdgeS003G011082P04LogP5 : Rat := ((29541881695780772923652595339329674744243271535772055640556692676404583993895322058009739867135006365401 : Rat) / 411775909231804707732495980489651517168171919526847164687003772540937183109631566243494740726987001273531651801)
def q11EdgeS003G011082P04LogP6 : Rat := ((14605814665713114959356182836476842786674386630888489155017376465238435630671734002327805896613255404828023723947503065729681 : Rat) / 5465037190983756063732913572772822714387626701764770860447463096019048226638040343572958723984473073716521554092782387080623527266961)
theorem q11EdgeS003G011082P04LogH6_exact : hsum (q11EdgeS003G011082P04LogY ^ 2) 6 0 = q11EdgeS003G011082P04LogH6 := by
  have hBridge1 : q11EdgeS003G011082P04LogY = N3.frac (-22235342091) (115203611381) := rfl
  have hInt2 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22235342091 : Int) * (-22235342091 : Int) * (13271872075224472727161 : Int) = (494410437903796252281 : Int) * 115203611381 * 115203611381 := rfl
  have hBridge6 : (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) = N3.frac (494410437903796252281) (13271872075224472727161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P04LogY ^ 2) = (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) := pow_two q11EdgeS003G011082P04LogY
  have hBridge8 : (q11EdgeS003G011082P04LogY ^ 2) = N3.frac (494410437903796252281) (13271872075224472727161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G011082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G011082P04LogH5_exact : hsum (q11EdgeS003G011082P04LogY ^ 2) 5 1 = q11EdgeS003G011082P04LogH5 := by
  have hBridge1 : q11EdgeS003G011082P04LogY = N3.frac (-22235342091) (115203611381) := rfl
  have hInt2 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22235342091 : Int) * (-22235342091 : Int) * (13271872075224472727161 : Int) = (494410437903796252281 : Int) * 115203611381 * 115203611381 := rfl
  have hBridge6 : (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) = N3.frac (494410437903796252281) (13271872075224472727161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P04LogY ^ 2) = (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) := pow_two q11EdgeS003G011082P04LogY
  have hBridge8 : (q11EdgeS003G011082P04LogY ^ 2) = N3.frac (494410437903796252281) (13271872075224472727161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (494410437903796252281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13271872075224472727161 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G011082P04LogY ^ 2) * q11EdgeS003G011082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082P04LogY ^ 2) * q11EdgeS003G011082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082P04LogY ^ 2) * q11EdgeS003G011082P04LogH6)) = q11EdgeS003G011082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P04LogY ^ 2) 5 0 q11EdgeS003G011082P04LogH6 q11EdgeS003G011082P04LogH5 q11EdgeS003G011082P04LogH6_exact hBridge32
theorem q11EdgeS003G011082P04LogH4_exact : hsum (q11EdgeS003G011082P04LogY ^ 2) 4 2 = q11EdgeS003G011082P04LogH4 := by
  have hBridge1 : q11EdgeS003G011082P04LogY = N3.frac (-22235342091) (115203611381) := rfl
  have hInt2 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22235342091 : Int) * (-22235342091 : Int) * (13271872075224472727161 : Int) = (494410437903796252281 : Int) * 115203611381 * 115203611381 := rfl
  have hBridge6 : (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) = N3.frac (494410437903796252281) (13271872075224472727161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P04LogY ^ 2) = (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) := pow_two q11EdgeS003G011082P04LogY
  have hBridge8 : (q11EdgeS003G011082P04LogY ^ 2) = N3.frac (494410437903796252281) (13271872075224472727161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P04LogH4 = N3.frac (150440286768603366269300) (1313915335447222799988939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145990592827469199998771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (494410437903796252281 : Int) * (1 : Int) * (145990592827469199998771 : Int) = (494410437903796252281 : Int) * 13271872075224472727161 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G011082P04LogY ^ 2) * q11EdgeS003G011082P04LogH5) = N3.frac (494410437903796252281) (145990592827469199998771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145990592827469199998771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1313915335447222799988939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 145990592827469199998771 + (494410437903796252281 : Int) * 9) * (1313915335447222799988939 : Int) = (150440286768603366269300 : Int) * 9 * 145990592827469199998771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082P04LogY ^ 2) * q11EdgeS003G011082P04LogH5)) = N3.frac (150440286768603366269300) (1313915335447222799988939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1313915335447222799988939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1313915335447222799988939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150440286768603366269300 : Int) * 1313915335447222799988939 = (150440286768603366269300 : Int) * 1313915335447222799988939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082P04LogY ^ 2) * q11EdgeS003G011082P04LogH5)) = q11EdgeS003G011082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P04LogY ^ 2) 4 1 q11EdgeS003G011082P04LogH5 q11EdgeS003G011082P04LogH4 q11EdgeS003G011082P04LogH5_exact hBridge32
theorem q11EdgeS003G011082P04LogH3_exact : hsum (q11EdgeS003G011082P04LogY ^ 2) 3 3 = q11EdgeS003G011082P04LogH3 := by
  have hBridge1 : q11EdgeS003G011082P04LogY = N3.frac (-22235342091) (115203611381) := rfl
  have hInt2 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22235342091 : Int) * (-22235342091 : Int) * (13271872075224472727161 : Int) = (494410437903796252281 : Int) * 115203611381 * 115203611381 := rfl
  have hBridge6 : (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) = N3.frac (494410437903796252281) (13271872075224472727161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P04LogY ^ 2) = (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) := pow_two q11EdgeS003G011082P04LogY
  have hBridge8 : (q11EdgeS003G011082P04LogY ^ 2) = N3.frac (494410437903796252281) (13271872075224472727161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P04LogH3 = N3.frac (1995418998460961911452881800811055482006865031) (13562979305346482724286784045480960449528233917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P04LogH4 = N3.frac (150440286768603366269300) (1313915335447222799988939) := rfl
  have hInt19 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1313915335447222799988939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1937568472192354674898112006497280064218319131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (494410437903796252281 : Int) * (150440286768603366269300 : Int) * (1937568472192354674898112006497280064218319131 : Int) = (8264360895515319507824256330539345398363700 : Int) * 13271872075224472727161 * 1313915335447222799988939 := rfl
  have hBridge23 : ((q11EdgeS003G011082P04LogY ^ 2) * q11EdgeS003G011082P04LogH4) = N3.frac (8264360895515319507824256330539345398363700) (1937568472192354674898112006497280064218319131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1937568472192354674898112006497280064218319131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13562979305346482724286784045480960449528233917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1937568472192354674898112006497280064218319131 + (8264360895515319507824256330539345398363700 : Int) * 7) * (13562979305346482724286784045480960449528233917 : Int) = (1995418998460961911452881800811055482006865031 : Int) * 7 * 1937568472192354674898112006497280064218319131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082P04LogY ^ 2) * q11EdgeS003G011082P04LogH4)) = N3.frac (1995418998460961911452881800811055482006865031) (13562979305346482724286784045480960449528233917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13562979305346482724286784045480960449528233917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13562979305346482724286784045480960449528233917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1995418998460961911452881800811055482006865031 : Int) * 13562979305346482724286784045480960449528233917 = (1995418998460961911452881800811055482006865031 : Int) * 13562979305346482724286784045480960449528233917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082P04LogY ^ 2) * q11EdgeS003G011082P04LogH4)) = q11EdgeS003G011082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P04LogY ^ 2) 3 2 q11EdgeS003G011082P04LogH4 q11EdgeS003G011082P04LogH3 q11EdgeS003G011082P04LogH4_exact hBridge32
theorem q11EdgeS003G011082P04LogH2_exact : hsum (q11EdgeS003G011082P04LogY ^ 2) 2 4 = q11EdgeS003G011082P04LogH2 := by
  have hBridge1 : q11EdgeS003G011082P04LogY = N3.frac (-22235342091) (115203611381) := rfl
  have hInt2 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22235342091 : Int) * (-22235342091 : Int) * (13271872075224472727161 : Int) = (494410437903796252281 : Int) * 115203611381 * 115203611381 := rfl
  have hBridge6 : (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) = N3.frac (494410437903796252281) (13271872075224472727161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P04LogY ^ 2) = (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) := pow_two q11EdgeS003G011082P04LogY
  have hBridge8 : (q11EdgeS003G011082P04LogY ^ 2) = N3.frac (494410437903796252281) (13271872075224472727161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P04LogH2 = N3.frac (184938906203628594814136516182422824390535400436139816891874891748192) (900030631497377006105155118949570580988162950485536754691084636598185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P04LogH3 = N3.frac (1995418998460961911452881800811055482006865031) (13562979305346482724286784045480960449528233917) := rfl
  have hInt19 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13562979305346482724286784045480960449528233917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (180006126299475401221031023789914116197632590097107350938216927319637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (494410437903796252281 : Int) * (1995418998460961911452881800811055482006865031 : Int) * (180006126299475401221031023789914116197632590097107350938216927319637 : Int) = (986555980830638718621098478501741638580562067806493190731592885711 : Int) * 13271872075224472727161 * 13562979305346482724286784045480960449528233917 := rfl
  have hBridge23 : ((q11EdgeS003G011082P04LogY ^ 2) * q11EdgeS003G011082P04LogH3) = N3.frac (986555980830638718621098478501741638580562067806493190731592885711) (180006126299475401221031023789914116197632590097107350938216927319637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (180006126299475401221031023789914116197632590097107350938216927319637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (900030631497377006105155118949570580988162950485536754691084636598185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 180006126299475401221031023789914116197632590097107350938216927319637 + (986555980830638718621098478501741638580562067806493190731592885711 : Int) * 5) * (900030631497377006105155118949570580988162950485536754691084636598185 : Int) = (184938906203628594814136516182422824390535400436139816891874891748192 : Int) * 5 * 180006126299475401221031023789914116197632590097107350938216927319637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082P04LogY ^ 2) * q11EdgeS003G011082P04LogH3)) = N3.frac (184938906203628594814136516182422824390535400436139816891874891748192) (900030631497377006105155118949570580988162950485536754691084636598185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (900030631497377006105155118949570580988162950485536754691084636598185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (900030631497377006105155118949570580988162950485536754691084636598185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (184938906203628594814136516182422824390535400436139816891874891748192 : Int) * 900030631497377006105155118949570580988162950485536754691084636598185 = (184938906203628594814136516182422824390535400436139816891874891748192 : Int) * 900030631497377006105155118949570580988162950485536754691084636598185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082P04LogY ^ 2) * q11EdgeS003G011082P04LogH3)) = q11EdgeS003G011082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P04LogY ^ 2) 2 3 q11EdgeS003G011082P04LogH3 q11EdgeS003G011082P04LogH2 q11EdgeS003G011082P04LogH3_exact hBridge32
theorem q11EdgeS003G011082P04LogH1_exact : hsum (q11EdgeS003G011082P04LogY ^ 2) 1 5 = q11EdgeS003G011082P04LogH1 := by
  have hBridge1 : q11EdgeS003G011082P04LogY = N3.frac (-22235342091) (115203611381) := rfl
  have hInt2 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22235342091 : Int) * (-22235342091 : Int) * (13271872075224472727161 : Int) = (494410437903796252281 : Int) * 115203611381 * 115203611381 := rfl
  have hBridge6 : (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) = N3.frac (494410437903796252281) (13271872075224472727161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P04LogY ^ 2) = (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) := pow_two q11EdgeS003G011082P04LogY
  have hBridge8 : (q11EdgeS003G011082P04LogY ^ 2) = N3.frac (494410437903796252281) (13271872075224472727161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P04LogH1 = N3.frac (12219398581821440998081386200847722929581322198055719412637243963409231942578465722565680641) (35835274215050056960364297934926119930049625678128613305177040253024151176962414650078408355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P04LogH2 = N3.frac (184938906203628594814136516182422824390535400436139816891874891748192) (900030631497377006105155118949570580988162950485536754691084636598185) := rfl
  have hInt19 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (900030631497377006105155118949570580988162950485536754691084636598185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11945091405016685653454765978308706643349875226042871101725680084341383725654138216692802785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (494410437903796252281 : Int) * (184938906203628594814136516182422824390535400436139816891874891748192 : Int) * (11945091405016685653454765978308706643349875226042871101725680084341383725654138216692802785 : Int) = (91435725601585114875540074179672095410482324004282770303854626355949405641442501957625952 : Int) * 13271872075224472727161 * 900030631497377006105155118949570580988162950485536754691084636598185 := rfl
  have hBridge23 : ((q11EdgeS003G011082P04LogY ^ 2) * q11EdgeS003G011082P04LogH2) = N3.frac (91435725601585114875540074179672095410482324004282770303854626355949405641442501957625952) (11945091405016685653454765978308706643349875226042871101725680084341383725654138216692802785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11945091405016685653454765978308706643349875226042871101725680084341383725654138216692802785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35835274215050056960364297934926119930049625678128613305177040253024151176962414650078408355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11945091405016685653454765978308706643349875226042871101725680084341383725654138216692802785 + (91435725601585114875540074179672095410482324004282770303854626355949405641442501957625952 : Int) * 3) * (35835274215050056960364297934926119930049625678128613305177040253024151176962414650078408355 : Int) = (12219398581821440998081386200847722929581322198055719412637243963409231942578465722565680641 : Int) * 3 * 11945091405016685653454765978308706643349875226042871101725680084341383725654138216692802785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082P04LogY ^ 2) * q11EdgeS003G011082P04LogH2)) = N3.frac (12219398581821440998081386200847722929581322198055719412637243963409231942578465722565680641) (35835274215050056960364297934926119930049625678128613305177040253024151176962414650078408355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35835274215050056960364297934926119930049625678128613305177040253024151176962414650078408355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35835274215050056960364297934926119930049625678128613305177040253024151176962414650078408355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12219398581821440998081386200847722929581322198055719412637243963409231942578465722565680641 : Int) * 35835274215050056960364297934926119930049625678128613305177040253024151176962414650078408355 = (12219398581821440998081386200847722929581322198055719412637243963409231942578465722565680641 : Int) * 35835274215050056960364297934926119930049625678128613305177040253024151176962414650078408355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082P04LogY ^ 2) * q11EdgeS003G011082P04LogH2)) = q11EdgeS003G011082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P04LogY ^ 2) 1 4 q11EdgeS003G011082P04LogH2 q11EdgeS003G011082P04LogH1 q11EdgeS003G011082P04LogH2_exact hBridge32
theorem q11EdgeS003G011082P04LogH0_exact : hsum (q11EdgeS003G011082P04LogY ^ 2) 0 6 = q11EdgeS003G011082P04LogH0 := by
  have hBridge1 : q11EdgeS003G011082P04LogY = N3.frac (-22235342091) (115203611381) := rfl
  have hInt2 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22235342091 : Int) * (-22235342091 : Int) * (13271872075224472727161 : Int) = (494410437903796252281 : Int) * 115203611381 * 115203611381 := rfl
  have hBridge6 : (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) = N3.frac (494410437903796252281) (13271872075224472727161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P04LogY ^ 2) = (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) := pow_two q11EdgeS003G011082P04LogY
  have hBridge8 : (q11EdgeS003G011082P04LogY ^ 2) = N3.frac (494410437903796252281) (13271872075224472727161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P04LogH0 = N3.frac (160547524455497934324747325495823771917686449839138424357886744275055352183626330560512911726139706481044923874092) (158533725054244812477010952488515834109746189017836158404496452428260815497208153003745475179889995490309685943385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P04LogH1 = N3.frac (12219398581821440998081386200847722929581322198055719412637243963409231942578465722565680641) (35835274215050056960364297934926119930049625678128613305177040253024151176962414650078408355) := rfl
  have hInt19 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35835274215050056960364297934926119930049625678128613305177040253024151176962414650078408355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158533725054244812477010952488515834109746189017836158404496452428260815497208153003745475179889995490309685943385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (494410437903796252281 : Int) * (12219398581821440998081386200847722929581322198055719412637243963409231942578465722565680641 : Int) * (158533725054244812477010952488515834109746189017836158404496452428260815497208153003745475179889995490309685943385 : Int) = (2013799401253121847736373007307937807940260821302265953390291846794536686418177556767436546249710990735237930707 : Int) * 13271872075224472727161 * 35835274215050056960364297934926119930049625678128613305177040253024151176962414650078408355 := rfl
  have hBridge23 : ((q11EdgeS003G011082P04LogY ^ 2) * q11EdgeS003G011082P04LogH1) = N3.frac (2013799401253121847736373007307937807940260821302265953390291846794536686418177556767436546249710990735237930707) (158533725054244812477010952488515834109746189017836158404496452428260815497208153003745475179889995490309685943385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158533725054244812477010952488515834109746189017836158404496452428260815497208153003745475179889995490309685943385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (158533725054244812477010952488515834109746189017836158404496452428260815497208153003745475179889995490309685943385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158533725054244812477010952488515834109746189017836158404496452428260815497208153003745475179889995490309685943385 + (2013799401253121847736373007307937807940260821302265953390291846794536686418177556767436546249710990735237930707 : Int) * 1) * (158533725054244812477010952488515834109746189017836158404496452428260815497208153003745475179889995490309685943385 : Int) = (160547524455497934324747325495823771917686449839138424357886744275055352183626330560512911726139706481044923874092 : Int) * 1 * 158533725054244812477010952488515834109746189017836158404496452428260815497208153003745475179889995490309685943385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082P04LogY ^ 2) * q11EdgeS003G011082P04LogH1)) = N3.frac (160547524455497934324747325495823771917686449839138424357886744275055352183626330560512911726139706481044923874092) (158533725054244812477010952488515834109746189017836158404496452428260815497208153003745475179889995490309685943385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158533725054244812477010952488515834109746189017836158404496452428260815497208153003745475179889995490309685943385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (158533725054244812477010952488515834109746189017836158404496452428260815497208153003745475179889995490309685943385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160547524455497934324747325495823771917686449839138424357886744275055352183626330560512911726139706481044923874092 : Int) * 158533725054244812477010952488515834109746189017836158404496452428260815497208153003745475179889995490309685943385 = (160547524455497934324747325495823771917686449839138424357886744275055352183626330560512911726139706481044923874092 : Int) * 158533725054244812477010952488515834109746189017836158404496452428260815497208153003745475179889995490309685943385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082P04LogY ^ 2) * q11EdgeS003G011082P04LogH1)) = q11EdgeS003G011082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P04LogY ^ 2) 0 5 q11EdgeS003G011082P04LogH1 q11EdgeS003G011082P04LogH0 q11EdgeS003G011082P04LogH1_exact hBridge32
theorem q11EdgeS003G011082P04LogP0_exact : (q11EdgeS003G011082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G011082P04LogP0 := by
  have hBridge1 : q11EdgeS003G011082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G011082P04LogP1_exact : (q11EdgeS003G011082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G011082P04LogP1 := by
  have hBridge1 : q11EdgeS003G011082P04LogP1 = N3.frac (494410437903796252281) (13271872075224472727161) := rfl
  have hBridge2 : q11EdgeS003G011082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082P04LogY = N3.frac (-22235342091) (115203611381) := rfl
  have hInt4 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22235342091 : Int) * (-22235342091 : Int) * (13271872075224472727161 : Int) = (494410437903796252281 : Int) * 115203611381 * 115203611381 := rfl
  have hBridge8 : (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) = N3.frac (494410437903796252281) (13271872075224472727161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P04LogY ^ 2) = (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) := pow_two q11EdgeS003G011082P04LogY
  have hBridge10 : (q11EdgeS003G011082P04LogY ^ 2) = N3.frac (494410437903796252281) (13271872075224472727161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (494410437903796252281 : Int) * (13271872075224472727161 : Int) = (494410437903796252281 : Int) * 1 * 13271872075224472727161 := rfl
  have hBridge15 : (q11EdgeS003G011082P04LogP0 * (q11EdgeS003G011082P04LogY ^ 2)) = N3.frac (494410437903796252281) (13271872075224472727161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (494410437903796252281 : Int) * 13271872075224472727161 = (494410437903796252281 : Int) * 13271872075224472727161 := rfl
  have hBridge19 : (q11EdgeS003G011082P04LogP0 * (q11EdgeS003G011082P04LogY ^ 2)) = q11EdgeS003G011082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P04LogY ^ 2) 0 q11EdgeS003G011082P04LogP0 q11EdgeS003G011082P04LogP1 q11EdgeS003G011082P04LogP0_exact hBridge19
theorem q11EdgeS003G011082P04LogP2_exact : (q11EdgeS003G011082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G011082P04LogP2 := by
  have hBridge1 : q11EdgeS003G011082P04LogP2 = N3.frac (244441681108223569915270579231180997702961) (176142588381123152263464727863389096747119921) := rfl
  have hBridge2 : q11EdgeS003G011082P04LogP1 = N3.frac (494410437903796252281) (13271872075224472727161) := rfl
  have hBridge3 : q11EdgeS003G011082P04LogY = N3.frac (-22235342091) (115203611381) := rfl
  have hInt4 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22235342091 : Int) * (-22235342091 : Int) * (13271872075224472727161 : Int) = (494410437903796252281 : Int) * 115203611381 * 115203611381 := rfl
  have hBridge8 : (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) = N3.frac (494410437903796252281) (13271872075224472727161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P04LogY ^ 2) = (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) := pow_two q11EdgeS003G011082P04LogY
  have hBridge10 : (q11EdgeS003G011082P04LogY ^ 2) = N3.frac (494410437903796252281) (13271872075224472727161) := hBridge9.trans hBridge8
  have hInt11 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (176142588381123152263464727863389096747119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (494410437903796252281 : Int) * (494410437903796252281 : Int) * (176142588381123152263464727863389096747119921 : Int) = (244441681108223569915270579231180997702961 : Int) * 13271872075224472727161 * 13271872075224472727161 := rfl
  have hBridge15 : (q11EdgeS003G011082P04LogP1 * (q11EdgeS003G011082P04LogY ^ 2)) = N3.frac (244441681108223569915270579231180997702961) (176142588381123152263464727863389096747119921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (176142588381123152263464727863389096747119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (176142588381123152263464727863389096747119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244441681108223569915270579231180997702961 : Int) * 176142588381123152263464727863389096747119921 = (244441681108223569915270579231180997702961 : Int) * 176142588381123152263464727863389096747119921 := rfl
  have hBridge19 : (q11EdgeS003G011082P04LogP1 * (q11EdgeS003G011082P04LogY ^ 2)) = q11EdgeS003G011082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P04LogY ^ 2) 1 q11EdgeS003G011082P04LogP1 q11EdgeS003G011082P04LogP2 q11EdgeS003G011082P04LogP1_exact hBridge19
theorem q11EdgeS003G011082P04LogP3_exact : (q11EdgeS003G011082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G011082P04LogP3 := by
  have hBridge1 : q11EdgeS003G011082P04LogP3 = N3.frac (120854518598656934782388761309823651321618404225475621456704041) (2337741899993187028844558750518365145423799871391004557639180874281) := rfl
  have hBridge2 : q11EdgeS003G011082P04LogP2 = N3.frac (244441681108223569915270579231180997702961) (176142588381123152263464727863389096747119921) := rfl
  have hBridge3 : q11EdgeS003G011082P04LogY = N3.frac (-22235342091) (115203611381) := rfl
  have hInt4 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22235342091 : Int) * (-22235342091 : Int) * (13271872075224472727161 : Int) = (494410437903796252281 : Int) * 115203611381 * 115203611381 := rfl
  have hBridge8 : (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) = N3.frac (494410437903796252281) (13271872075224472727161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P04LogY ^ 2) = (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) := pow_two q11EdgeS003G011082P04LogY
  have hBridge10 : (q11EdgeS003G011082P04LogY ^ 2) = N3.frac (494410437903796252281) (13271872075224472727161) := hBridge9.trans hBridge8
  have hInt11 : (176142588381123152263464727863389096747119921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2337741899993187028844558750518365145423799871391004557639180874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (244441681108223569915270579231180997702961 : Int) * (494410437903796252281 : Int) * (2337741899993187028844558750518365145423799871391004557639180874281 : Int) = (120854518598656934782388761309823651321618404225475621456704041 : Int) * 176142588381123152263464727863389096747119921 * 13271872075224472727161 := rfl
  have hBridge15 : (q11EdgeS003G011082P04LogP2 * (q11EdgeS003G011082P04LogY ^ 2)) = N3.frac (120854518598656934782388761309823651321618404225475621456704041) (2337741899993187028844558750518365145423799871391004557639180874281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2337741899993187028844558750518365145423799871391004557639180874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2337741899993187028844558750518365145423799871391004557639180874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120854518598656934782388761309823651321618404225475621456704041 : Int) * 2337741899993187028844558750518365145423799871391004557639180874281 = (120854518598656934782388761309823651321618404225475621456704041 : Int) * 2337741899993187028844558750518365145423799871391004557639180874281 := rfl
  have hBridge19 : (q11EdgeS003G011082P04LogP2 * (q11EdgeS003G011082P04LogY ^ 2)) = q11EdgeS003G011082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P04LogY ^ 2) 2 q11EdgeS003G011082P04LogP2 q11EdgeS003G011082P04LogP3 q11EdgeS003G011082P04LogP2_exact hBridge19
theorem q11EdgeS003G011082P04LogP4_exact : (q11EdgeS003G011082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G011082P04LogP4 := by
  have hBridge1 : q11EdgeS003G011082P04LogP4 = N3.frac (59751735463014463719531876999432600595449451553854054871836222667774459158388167521) (31026211441601780918064327216386251021687987600111353510975792426860736949751008355046241) := rfl
  have hBridge2 : q11EdgeS003G011082P04LogP3 = N3.frac (120854518598656934782388761309823651321618404225475621456704041) (2337741899993187028844558750518365145423799871391004557639180874281) := rfl
  have hBridge3 : q11EdgeS003G011082P04LogY = N3.frac (-22235342091) (115203611381) := rfl
  have hInt4 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22235342091 : Int) * (-22235342091 : Int) * (13271872075224472727161 : Int) = (494410437903796252281 : Int) * 115203611381 * 115203611381 := rfl
  have hBridge8 : (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) = N3.frac (494410437903796252281) (13271872075224472727161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P04LogY ^ 2) = (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) := pow_two q11EdgeS003G011082P04LogY
  have hBridge10 : (q11EdgeS003G011082P04LogY ^ 2) = N3.frac (494410437903796252281) (13271872075224472727161) := hBridge9.trans hBridge8
  have hInt11 : (2337741899993187028844558750518365145423799871391004557639180874281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31026211441601780918064327216386251021687987600111353510975792426860736949751008355046241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120854518598656934782388761309823651321618404225475621456704041 : Int) * (494410437903796252281 : Int) * (31026211441601780918064327216386251021687987600111353510975792426860736949751008355046241 : Int) = (59751735463014463719531876999432600595449451553854054871836222667774459158388167521 : Int) * 2337741899993187028844558750518365145423799871391004557639180874281 * 13271872075224472727161 := rfl
  have hBridge15 : (q11EdgeS003G011082P04LogP3 * (q11EdgeS003G011082P04LogY ^ 2)) = N3.frac (59751735463014463719531876999432600595449451553854054871836222667774459158388167521) (31026211441601780918064327216386251021687987600111353510975792426860736949751008355046241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31026211441601780918064327216386251021687987600111353510975792426860736949751008355046241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31026211441601780918064327216386251021687987600111353510975792426860736949751008355046241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59751735463014463719531876999432600595449451553854054871836222667774459158388167521 : Int) * 31026211441601780918064327216386251021687987600111353510975792426860736949751008355046241 = (59751735463014463719531876999432600595449451553854054871836222667774459158388167521 : Int) * 31026211441601780918064327216386251021687987600111353510975792426860736949751008355046241 := rfl
  have hBridge19 : (q11EdgeS003G011082P04LogP3 * (q11EdgeS003G011082P04LogY ^ 2)) = q11EdgeS003G011082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P04LogY ^ 2) 3 q11EdgeS003G011082P04LogP3 q11EdgeS003G011082P04LogP4 q11EdgeS003G011082P04LogP3_exact hBridge19
theorem q11EdgeS003G011082P04LogP5_exact : (q11EdgeS003G011082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G011082P04LogP5 := by
  have hBridge1 : q11EdgeS003G011082P04LogP5 = N3.frac (29541881695780772923652595339329674744243271535772055640556692676404583993895322058009739867135006365401) (411775909231804707732495980489651517168171919526847164687003772540937183109631566243494740726987001273531651801) := rfl
  have hBridge2 : q11EdgeS003G011082P04LogP4 = N3.frac (59751735463014463719531876999432600595449451553854054871836222667774459158388167521) (31026211441601780918064327216386251021687987600111353510975792426860736949751008355046241) := rfl
  have hBridge3 : q11EdgeS003G011082P04LogY = N3.frac (-22235342091) (115203611381) := rfl
  have hInt4 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22235342091 : Int) * (-22235342091 : Int) * (13271872075224472727161 : Int) = (494410437903796252281 : Int) * 115203611381 * 115203611381 := rfl
  have hBridge8 : (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) = N3.frac (494410437903796252281) (13271872075224472727161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P04LogY ^ 2) = (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) := pow_two q11EdgeS003G011082P04LogY
  have hBridge10 : (q11EdgeS003G011082P04LogY ^ 2) = N3.frac (494410437903796252281) (13271872075224472727161) := hBridge9.trans hBridge8
  have hInt11 : (31026211441601780918064327216386251021687987600111353510975792426860736949751008355046241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (411775909231804707732495980489651517168171919526847164687003772540937183109631566243494740726987001273531651801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59751735463014463719531876999432600595449451553854054871836222667774459158388167521 : Int) * (494410437903796252281 : Int) * (411775909231804707732495980489651517168171919526847164687003772540937183109631566243494740726987001273531651801 : Int) = (29541881695780772923652595339329674744243271535772055640556692676404583993895322058009739867135006365401 : Int) * 31026211441601780918064327216386251021687987600111353510975792426860736949751008355046241 * 13271872075224472727161 := rfl
  have hBridge15 : (q11EdgeS003G011082P04LogP4 * (q11EdgeS003G011082P04LogY ^ 2)) = N3.frac (29541881695780772923652595339329674744243271535772055640556692676404583993895322058009739867135006365401) (411775909231804707732495980489651517168171919526847164687003772540937183109631566243494740726987001273531651801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (411775909231804707732495980489651517168171919526847164687003772540937183109631566243494740726987001273531651801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (411775909231804707732495980489651517168171919526847164687003772540937183109631566243494740726987001273531651801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29541881695780772923652595339329674744243271535772055640556692676404583993895322058009739867135006365401 : Int) * 411775909231804707732495980489651517168171919526847164687003772540937183109631566243494740726987001273531651801 = (29541881695780772923652595339329674744243271535772055640556692676404583993895322058009739867135006365401 : Int) * 411775909231804707732495980489651517168171919526847164687003772540937183109631566243494740726987001273531651801 := rfl
  have hBridge19 : (q11EdgeS003G011082P04LogP4 * (q11EdgeS003G011082P04LogY ^ 2)) = q11EdgeS003G011082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P04LogY ^ 2) 4 q11EdgeS003G011082P04LogP4 q11EdgeS003G011082P04LogP5 q11EdgeS003G011082P04LogP4_exact hBridge19
theorem q11EdgeS003G011082P04LogP6_exact : (q11EdgeS003G011082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G011082P04LogP6 := by
  have hBridge1 : q11EdgeS003G011082P04LogP6 = N3.frac (14605814665713114959356182836476842786674386630888489155017376465238435630671734002327805896613255404828023723947503065729681) (5465037190983756063732913572772822714387626701764770860447463096019048226638040343572958723984473073716521554092782387080623527266961) := rfl
  have hBridge2 : q11EdgeS003G011082P04LogP5 = N3.frac (29541881695780772923652595339329674744243271535772055640556692676404583993895322058009739867135006365401) (411775909231804707732495980489651517168171919526847164687003772540937183109631566243494740726987001273531651801) := rfl
  have hBridge3 : q11EdgeS003G011082P04LogY = N3.frac (-22235342091) (115203611381) := rfl
  have hInt4 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22235342091 : Int) * (-22235342091 : Int) * (13271872075224472727161 : Int) = (494410437903796252281 : Int) * 115203611381 * 115203611381 := rfl
  have hBridge8 : (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) = N3.frac (494410437903796252281) (13271872075224472727161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P04LogY ^ 2) = (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) := pow_two q11EdgeS003G011082P04LogY
  have hBridge10 : (q11EdgeS003G011082P04LogY ^ 2) = N3.frac (494410437903796252281) (13271872075224472727161) := hBridge9.trans hBridge8
  have hInt11 : (411775909231804707732495980489651517168171919526847164687003772540937183109631566243494740726987001273531651801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5465037190983756063732913572772822714387626701764770860447463096019048226638040343572958723984473073716521554092782387080623527266961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29541881695780772923652595339329674744243271535772055640556692676404583993895322058009739867135006365401 : Int) * (494410437903796252281 : Int) * (5465037190983756063732913572772822714387626701764770860447463096019048226638040343572958723984473073716521554092782387080623527266961 : Int) = (14605814665713114959356182836476842786674386630888489155017376465238435630671734002327805896613255404828023723947503065729681 : Int) * 411775909231804707732495980489651517168171919526847164687003772540937183109631566243494740726987001273531651801 * 13271872075224472727161 := rfl
  have hBridge15 : (q11EdgeS003G011082P04LogP5 * (q11EdgeS003G011082P04LogY ^ 2)) = N3.frac (14605814665713114959356182836476842786674386630888489155017376465238435630671734002327805896613255404828023723947503065729681) (5465037190983756063732913572772822714387626701764770860447463096019048226638040343572958723984473073716521554092782387080623527266961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5465037190983756063732913572772822714387626701764770860447463096019048226638040343572958723984473073716521554092782387080623527266961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5465037190983756063732913572772822714387626701764770860447463096019048226638040343572958723984473073716521554092782387080623527266961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14605814665713114959356182836476842786674386630888489155017376465238435630671734002327805896613255404828023723947503065729681 : Int) * 5465037190983756063732913572772822714387626701764770860447463096019048226638040343572958723984473073716521554092782387080623527266961 = (14605814665713114959356182836476842786674386630888489155017376465238435630671734002327805896613255404828023723947503065729681 : Int) * 5465037190983756063732913572772822714387626701764770860447463096019048226638040343572958723984473073716521554092782387080623527266961 := rfl
  have hBridge19 : (q11EdgeS003G011082P04LogP5 * (q11EdgeS003G011082P04LogY ^ 2)) = q11EdgeS003G011082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P04LogY ^ 2) 5 q11EdgeS003G011082P04LogP5 q11EdgeS003G011082P04LogP6 q11EdgeS003G011082P04LogP5_exact hBridge19
def q11EdgeS003G011082P04LogPositive : QI := ⟨((273605981135 : Rat) / 274877906944), ((1094423926899 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G011082P04LogPositive_exact : logPos q11EdgeS003G011082P04LogArgument q11EdgeS003G011082P04LogK = q11EdgeS003G011082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G011082P04LogArgument q11EdgeS003G011082P04LogK q11EdgeS003G011082P04LogDown q11EdgeS003G011082P04LogUp q11EdgeS003G011082P04LogY q11EdgeS003G011082P04LogH0 q11EdgeS003G011082P04LogP6 q11EdgeS003G011082P04LogPositive
    q11EdgeS003G011082P04LogDown_exact q11EdgeS003G011082P04LogUp_exact q11EdgeS003G011082P04LogY_exact q11EdgeS003G011082P04LogH0_exact q11EdgeS003G011082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P04LogDown = N3.frac (46484134645) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G011082P04LogUp = N3.frac (743746154321) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G011082P04LogY = N3.frac (-22235342091) (115203611381) := rfl
  have hBridge7 : q11EdgeS003G011082P04LogH0 = N3.frac (160547524455497934324747325495823771917686449839138424357886744275055352183626330560512911726139706481044923874092) (158533725054244812477010952488515834109746189017836158404496452428260815497208153003745475179889995490309685943385) := rfl
  have hBridge8 : q11EdgeS003G011082P04LogP6 = N3.frac (14605814665713114959356182836476842786674386630888489155017376465238435630671734002327805896613255404828023723947503065729681) (5465037190983756063732913572772822714387626701764770860447463096019048226638040343572958723984473073716521554092782387080623527266961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (46484134645 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46484134644 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G011082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (115203611381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115203611380 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-22235342091 : Int) * 1 < (0 : Int) * 115203611381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22235342090 rfl
  have hBridge16 : q11EdgeS003G011082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G011082P04LogY) = N3.frac (22235342091) (115203611381) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-22235342091) (115203611381))
  have hInt18 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (158533725054244812477010952488515834109746189017836158404496452428260815497208153003745475179889995490309685943385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18263657651931522521036789766967633018244264064156566870361566308538512770250510349108281560061228106795479610761883907664685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-22235342091 : Int) * (160547524455497934324747325495823771917686449839138424357886744275055352183626330560512911726139706481044923874092 : Int) * (18263657651931522521036789766967633018244264064156566870361566308538512770250510349108281560061228106795479610761883907664685 : Int) = (-3569829128131185075454607869536967760439717305448554786300338772790091553763415308928052368653201680464363689479488632006372 : Int) * 115203611381 * 158533725054244812477010952488515834109746189017836158404496452428260815497208153003745475179889995490309685943385 := rfl
  have hBridge22 : (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogH0) = N3.frac (-3569829128131185075454607869536967760439717305448554786300338772790091553763415308928052368653201680464363689479488632006372) (18263657651931522521036789766967633018244264064156566870361566308538512770250510349108281560061228106795479610761883907664685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18263657651931522521036789766967633018244264064156566870361566308538512770250510349108281560061228106795479610761883907664685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18263657651931522521036789766967633018244264064156566870361566308538512770250510349108281560061228106795479610761883907664685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3569829128131185075454607869536967760439717305448554786300338772790091553763415308928052368653201680464363689479488632006372 : Int) * (18263657651931522521036789766967633018244264064156566870361566308538512770250510349108281560061228106795479610761883907664685 : Int) = (-7139658256262370150909215739073935520879434610897109572600677545580183107526830617856104737306403360928727378958977264012744 : Int) * 1 * 18263657651931522521036789766967633018244264064156566870361566308538512770250510349108281560061228106795479610761883907664685 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogH0)) = N3.frac (-7139658256262370150909215739073935520879434610897109572600677545580183107526830617856104737306403360928727378958977264012744) (18263657651931522521036789766967633018244264064156566870361566308538512770250510349108281560061228106795479610761883907664685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5465037190983756063732913572772822714387626701764770860447463096019048226638040343572958723984473073716521554092782387080623527266961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (629592020732804510649988843416580530586721703945007449083502522281117520075106011892378857858260879862496714476815072138237667950428432084883141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22235342091 : Int) * (14605814665713114959356182836476842786674386630888489155017376465238435630671734002327805896613255404828023723947503065729681 : Int) * (629592020732804510649988843416580530586721703945007449083502522281117520075106011892378857858260879862496714476815072138237667950428432084883141 : Int) = (324765285609875919586494286485005312561330722965402503635954894753908986129669337665915354432642712251505800525436479591770715567302971 : Int) * 115203611381 * 5465037190983756063732913572772822714387626701764770860447463096019048226638040343572958723984473073716521554092782387080623527266961 := rfl
  have hBridge32 : ((-q11EdgeS003G011082P04LogY) * q11EdgeS003G011082P04LogP6) = N3.frac (324765285609875919586494286485005312561330722965402503635954894753908986129669337665915354432642712251505800525436479591770715567302971) (629592020732804510649988843416580530586721703945007449083502522281117520075106011892378857858260879862496714476815072138237667950428432084883141) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (115203611381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-22235342091 : Int) * (-22235342091 : Int) * (13271872075224472727161 : Int) = (494410437903796252281 : Int) * 115203611381 * 115203611381 := rfl
  have hBridge37 : (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) = N3.frac (494410437903796252281) (13271872075224472727161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G011082P04LogY ^ 2) = (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogY) := pow_two q11EdgeS003G011082P04LogY
  have hBridge39 : (q11EdgeS003G011082P04LogY ^ 2) = N3.frac (494410437903796252281) (13271872075224472727161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13271872075224472727161 - (494410437903796252281 : Int) * 1) * (13271872075224472727161 : Int) = (12777461637320676474880 : Int) * 1 * 13271872075224472727161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G011082P04LogY ^ 2)) = N3.frac (12777461637320676474880) (13271872075224472727161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (629592020732804510649988843416580530586721703945007449083502522281117520075106011892378857858260879862496714476815072138237667950428432084883141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13271872075224472727161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (606138142869385073552689987995481841809281668567289104609204300911618424659137650870868420223246377630598237292925752069431683869524819737313280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12777461637320676474880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (324765285609875919586494286485005312561330722965402503635954894753908986129669337665915354432642712251505800525436479591770715567302971 : Int) * 13271872075224472727161 * (606138142869385073552689987995481841809281668567289104609204300911618424659137650870868420223246377630598237292925752069431683869524819737313280 : Int) = (324765285609875919586494286485005312561330722965402503635954894753908986129669337665915354432642712251505800525436479591770715567302971 : Int) * 629592020732804510649988843416580530586721703945007449083502522281117520075106011892378857858260879862496714476815072138237667950428432084883141 * (12777461637320676474880 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G011082P04LogY) * q11EdgeS003G011082P04LogP6) / ((1 : Rat) - (q11EdgeS003G011082P04LogY ^ 2))) = N3.frac (324765285609875919586494286485005312561330722965402503635954894753908986129669337665915354432642712251505800525436479591770715567302971) (606138142869385073552689987995481841809281668567289104609204300911618424659137650870868420223246377630598237292925752069431683869524819737313280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (606138142869385073552689987995481841809281668567289104609204300911618424659137650870868420223246377630598237292925752069431683869524819737313280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (303069071434692536776344993997740920904640834283644552304602150455809212329568825435434210111623188815299118646462876034715841934762409868656640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (324765285609875919586494286485005312561330722965402503635954894753908986129669337665915354432642712251505800525436479591770715567302971 : Int) * (303069071434692536776344993997740920904640834283644552304602150455809212329568825435434210111623188815299118646462876034715841934762409868656640 : Int) = (324765285609875919586494286485005312561330722965402503635954894753908986129669337665915354432642712251505800525436479591770715567302971 : Int) * 1 * 606138142869385073552689987995481841809281668567289104609204300911618424659137650870868420223246377630598237292925752069431683869524819737313280 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G011082P04LogY) * q11EdgeS003G011082P04LogP6) / ((1 : Rat) - (q11EdgeS003G011082P04LogY ^ 2)))) = N3.frac (324765285609875919586494286485005312561330722965402503635954894753908986129669337665915354432642712251505800525436479591770715567302971) (303069071434692536776344993997740920904640834283644552304602150455809212329568825435434210111623188815299118646462876034715841934762409868656640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G011082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G011082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G011082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G011082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((743746154321 : Int) * 68719476736 - (46484134645 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS003G011082P04LogUp - q11EdgeS003G011082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (743746154320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (46484134645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (743746154320 : Int) = (1 : Int) * 1099511627776 * (46484134645 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G011082P04LogUp - q11EdgeS003G011082P04LogDown) / q11EdgeS003G011082P04LogDown) = N3.frac (1) (743746154320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (18263657651931522521036789766967633018244264064156566870361566308538512770250510349108281560061228106795479610761883907664685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (303069071434692536776344993997740920904640834283644552304602150455809212329568825435434210111623188815299118646462876034715841934762409868656640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (23336318500471325331778564537826050909657344239840630527454365585097309349376799558528434178594985538778032135777641454673119828976705559886561280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7139658256262370150909215739073935520879434610897109572600677545580183107526830617856104737306403360928727378958977264012744 : Int) * 303069071434692536776344993997740920904640834283644552304602150455809212329568825435434210111623188815299118646462876034715841934762409868656640 - (324765285609875919586494286485005312561330722965402503635954894753908986129669337665915354432642712251505800525436479591770715567302971 : Int) * 18263657651931522521036789766967633018244264064156566870361566308538512770250510349108281560061228106795479610761883907664685) * (23336318500471325331778564537826050909657344239840630527454365585097309349376799558528434178594985538778032135777641454673119828976705559886561280 : Int) = (-9122670972304153997100696740176171454821432243373653012996050099066606623358566713100540350749430262209705306577336801107325313791905281613915839 : Int) * 18263657651931522521036789766967633018244264064156566870361566308538512770250510349108281560061228106795479610761883907664685 * 303069071434692536776344993997740920904640834283644552304602150455809212329568825435434210111623188815299118646462876034715841934762409868656640 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082P04LogY) * q11EdgeS003G011082P04LogP6) / ((1 : Rat) - (q11EdgeS003G011082P04LogY ^ 2))))) = N3.frac (-9122670972304153997100696740176171454821432243373653012996050099066606623358566713100540350749430262209705306577336801107325313791905281613915839) (23336318500471325331778564537826050909657344239840630527454365585097309349376799558528434178594985538778032135777641454673119828976705559886561280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G011082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (23336318500471325331778564537826050909657344239840630527454365585097309349376799558528434178594985538778032135777641454673119828976705559886561280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2225524759337551625421387151510815707174047874435484936471401747235995230615310626843303125247477105977824414804233689753829939744635158528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9122670972304153997100696740176171454821432243373653012996050099066606623358566713100540350749430262209705306577336801107325313791905281613915839 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 23336318500471325331778564537826050909657344239840630527454365585097309349376799558528434178594985538778032135777641454673119828976705559886561280) * (2225524759337551625421387151510815707174047874435484936471401747235995230615310626843303125247477105977824414804233689753829939744635158528000000000000000000000 : Int) = (2215226724071219045531197690390179308741725632015080666895470724855376689972616032134994108248788554108773876840722377234361452981712182416498693245921169156977 : Int) * 23336318500471325331778564537826050909657344239840630527454365585097309349376799558528434178594985538778032135777641454673119828976705559886561280 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082P04LogY) * q11EdgeS003G011082P04LogP6) / ((1 : Rat) - (q11EdgeS003G011082P04LogY ^ 2))))) + ((q11EdgeS003G011082P04LogK : Rat) * L2.lo)) = N3.frac (2215226724071219045531197690390179308741725632015080666895470724855376689972616032134994108248788554108773876840722377234361452981712182416498693245921169156977) (2225524759337551625421387151510815707174047874435484936471401747235995230615310626843303125247477105977824414804233689753829939744635158528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (18263657651931522521036789766967633018244264064156566870361566308538512770250510349108281560061228106795479610761883907664685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (303069071434692536776344993997740920904640834283644552304602150455809212329568825435434210111623188815299118646462876034715841934762409868656640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4667263700094265066355712907565210181931468847968126105490873117019461869875359911705686835718997107755606427155528290934623965795341111977312256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7139658256262370150909215739073935520879434610897109572600677545580183107526830617856104737306403360928727378958977264012744 : Int) * 303069071434692536776344993997740920904640834283644552304602150455809212329568825435434210111623188815299118646462876034715841934762409868656640 + (324765285609875919586494286485005312561330722965402503635954894753908986129669337665915354432642712251505800525436479591770715567302971 : Int) * 18263657651931522521036789766967633018244264064156566870361566308538512770250510349108281560061228106795479610761883907664685) * (4667263700094265066355712907565210181931468847968126105490873117019461869875359911705686835718997107755606427155528290934623965795341111977312256 : Int) = (-1824534184458060002635961024771210267226122821785744335264812907825910566251316569826292470039693135916545523969088704038021491331843016849851661 : Int) * 18263657651931522521036789766967633018244264064156566870361566308538512770250510349108281560061228106795479610761883907664685 * 303069071434692536776344993997740920904640834283644552304602150455809212329568825435434210111623188815299118646462876034715841934762409868656640 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P04LogY) * q11EdgeS003G011082P04LogP6) / ((1 : Rat) - (q11EdgeS003G011082P04LogY ^ 2))))) = N3.frac (-1824534184458060002635961024771210267226122821785744335264812907825910566251316569826292470039693135916545523969088704038021491331843016849851661) (4667263700094265066355712907565210181931468847968126105490873117019461869875359911705686835718997107755606427155528290934623965795341111977312256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4667263700094265066355712907565210181931468847968126105490873117019461869875359911705686835718997107755606427155528290934623965795341111977312256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (743746154320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (23336318500471325331778564537826050909657344239840630527454365585097309349376799558528434178594985538778032135777641454673119828976705559886561280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1824534184458060002635961024771210267226122821785744335264812907825910566251316569826292470039693135916545523969088704038021491331843016849851661 : Int) * 743746154320 + (1 : Int) * 4667263700094265066355712907565210181931468847968126105490873117019461869875359911705686835718997107755606427155528290934623965795341111977312256) * (23336318500471325331778564537826050909657344239840630527454365585097309349376799558528434178594985538778032135777641454673119828976705559886561280 : Int) = (-9122670922258923288251650707672315142505832730967166122126008338916816831660379505969580628727773834757438486054930488074564616248507681925601601 : Int) * 4667263700094265066355712907565210181931468847968126105490873117019461869875359911705686835718997107755606427155528290934623965795341111977312256 * 743746154320 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P04LogY) * q11EdgeS003G011082P04LogP6) / ((1 : Rat) - (q11EdgeS003G011082P04LogY ^ 2))))) + ((q11EdgeS003G011082P04LogUp - q11EdgeS003G011082P04LogDown) / q11EdgeS003G011082P04LogDown)) = N3.frac (-9122670922258923288251650707672315142505832730967166122126008338916816831660379505969580628727773834757438486054930488074564616248507681925601601) (23336318500471325331778564537826050909657344239840630527454365585097309349376799558528434178594985538778032135777641454673119828976705559886561280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G011082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (23336318500471325331778564537826050909657344239840630527454365585097309349376799558528434178594985538778032135777641454673119828976705559886561280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2225524759337551625421387151510815707174047874435484936471401747235995230615310626843303125247477105977824414804233689753829939744635158528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9122670922258923288251650707672315142505832730967166122126008338916816831660379505969580628727773834757438486054930488074564616248507681925601601 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 23336318500471325331778564537826050909657344239840630527454365585097309349376799558528434178594985538778032135777641454673119828976705559886561280) * (2225524759337551625421387151510815707174047874435484936471401747235995230615310626843303125247477105977824414804233689753829939744635158528000000000000000000000 : Int) = (2215226728843904164101117149685909800664023743118342518462677722596071790065799162237261787531969747133344693727585731355599852660414811753586370024519326192783 : Int) * 23336318500471325331778564537826050909657344239840630527454365585097309349376799558528434178594985538778032135777641454673119828976705559886561280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P04LogY) * q11EdgeS003G011082P04LogP6) / ((1 : Rat) - (q11EdgeS003G011082P04LogY ^ 2))))) + ((q11EdgeS003G011082P04LogUp - q11EdgeS003G011082P04LogDown) / q11EdgeS003G011082P04LogDown)) + ((q11EdgeS003G011082P04LogK : Rat) * L2.hi)) = N3.frac (2215226728843904164101117149685909800664023743118342518462677722596071790065799162237261787531969747133344693727585731355599852660414811753586370024519326192783) (2225524759337551625421387151510815707174047874435484936471401747235995230615310626843303125247477105977824414804233689753829939744635158528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2225524759337551625421387151510815707174047874435484936471401747235995230615310626843303125247477105977824414804233689753829939744635158528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1094423924540 : Int) * 2225524759337551625421387151510815707174047874435484936471401747235995230615310626843303125247477105977824414804233689753829939744635158528000000000000000000000 ≤ (2215226724071219045531197690390179308741725632015080666895470724855376689972616032134994108248788554108773876840722377234361452981712182416498693245921169156977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1299794016129673544559207817032308450555161827102573442458848734707335116766418582603998850123328027570498728989737056795514841615113932279681772364826937393152 rfl
  have hInt115 : (2215226724071219045531197690390179308741725632015080666895470724855376689972616032134994108248788554108773876840722377234361452981712182416498693245921169156977 : Int) * 1099511627776 < ((1094423924540 : Int)+1) * 2225524759337551625421387151510815707174047874435484936471401747235995230615310626843303125247477105977824414804233689753829939744635158528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 925730743207878080862179334478507256618886047332911494012553012528660113848892044239304275124149078407325685814496632958315098129521226248318227635173062606847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082P04LogY) * q11EdgeS003G011082P04LogP6) / ((1 : Rat) - (q11EdgeS003G011082P04LogY ^ 2))))) + ((q11EdgeS003G011082P04LogK : Rat) * L2.lo))) = N3.frac (1094423924540) 1099511627776 := root129_rdn_cert (1094423924540 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2225524759337551625421387151510815707174047874435484936471401747235995230615310626843303125247477105977824414804233689753829939744635158528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1094423926899 : Int)-1) * 2225524759337551625421387151510815707174047874435484936471401747235995230615310626843303125247477105977824414804233689753829939744635158528000000000000000000000 < (2215226728843904164101117149685909800664023743118342518462677722596071790065799162237261787531969747133344693727585731355599852660414811753586370024519326192783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1135195079286650760394712295012086384027811548052555990703152613393613985871081883619695918567827770921683941332647500952120306037853425322297374197549113540607 rfl
  have hInt119 : (2215226728843904164101117149685909800664023743118342518462677722596071790065799162237261787531969747133344693727585731355599852660414811753586370024519326192783 : Int) * 1099511627776 ≤ (1094423926899 : Int) * 2225524759337551625421387151510815707174047874435484936471401747235995230615310626843303125247477105977824414804233689753829939744635158528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1090329680050900865026674856498729323146236326382928945768249133842381244744228743223607206679649335056140473471586188801709633706781733205702625802450886459392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P04LogY) * q11EdgeS003G011082P04LogP6) / ((1 : Rat) - (q11EdgeS003G011082P04LogY ^ 2))))) + ((q11EdgeS003G011082P04LogUp - q11EdgeS003G011082P04LogDown) / q11EdgeS003G011082P04LogDown)) + ((q11EdgeS003G011082P04LogK : Rat) * L2.hi))) = N3.frac (1094423926899) 1099511627776 := root129_rup_cert (1094423926899 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G011082P04LogPositive.lo = N3.frac (273605981135) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G011082P04LogPositive.hi = N3.frac (1094423926899) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1094423924540 : Int) * 274877906944 = (273605981135 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082P04LogY) * q11EdgeS003G011082P04LogP6) / ((1 : Rat) - (q11EdgeS003G011082P04LogY ^ 2))))) + ((q11EdgeS003G011082P04LogK : Rat) * L2.lo))) = q11EdgeS003G011082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1094423926899 : Int) * 1099511627776 = (1094423926899 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G011082P04LogY * q11EdgeS003G011082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P04LogY) * q11EdgeS003G011082P04LogP6) / ((1 : Rat) - (q11EdgeS003G011082P04LogY ^ 2))))) + ((q11EdgeS003G011082P04LogUp - q11EdgeS003G011082P04LogDown) / q11EdgeS003G011082P04LogDown)) + ((q11EdgeS003G011082P04LogK : Rat) * L2.hi))) = q11EdgeS003G011082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G011082P04LogValue : QI := ⟨((273605981135 : Rat) / 274877906944), ((1094423926899 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G011082P04LogValue_exact : logI q11EdgeS003G011082P04LogArgument = q11EdgeS003G011082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G011082P04LogArgument q11EdgeS003G011082P04LogK q11EdgeS003G011082P04LogPositive q11EdgeS003G011082P04LogValue q11EdgeS003G011082P04LogK_exact q11EdgeS003G011082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P04LogArgument = N3.frac (1056984404307726155007125589259134029321) (390646269618942091866053022258025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390646269618942091866053022258025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390646269618942091866053022258024999999 rfl
  have hInt7 : (0 : Int) * 390646269618942091866053022258025000000 < (1056984404307726155007125589259134029321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1056984404307726155007125589259134029320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G011082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082P04LogPositive.lo = N3.frac (273605981135) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G011082P04LogPositive.hi = N3.frac (1094423926899) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G011082P04LogValue.lo = N3.frac (273605981135) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G011082P04LogValue.hi = N3.frac (1094423926899) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (273605981135 : Int) * 274877906944 = (273605981135 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G011082P04LogPositive.lo = q11EdgeS003G011082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1094423926899 : Int) * 1099511627776 = (1094423926899 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G011082P04LogPositive.hi = q11EdgeS003G011082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G011082P04AtanMagnitude : Rat := ((32141344688280548611 : Rat) / 4890640646875000000)
def q11EdgeS003G011082P04AtanReduced : Rat := ((4890640646875000000 : Rat) / 32141344688280548611)
def q11EdgeS003G011082P04AtanRatio : Rat := ((-12578782100780548611 : Rat) / 133456019399997194444)
def q11EdgeS003G011082P04AtanDown : Rat := ((-25908380239 : Rat) / 274877906944)
def q11EdgeS003G011082P04AtanUp : Rat := ((-103633520955 : Rat) / 1099511627776)
def q11EdgeS003G011082P04AtanIndex : Nat := 1
theorem q11EdgeS003G011082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G011082P04AtanArgument = q11EdgeS003G011082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G011082P04AtanArgument = N3.frac (32141344688280548611) (4890640646875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (0 : Int) * 4890640646875000000 ≤ (32141344688280548611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32141344688280548611 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G011082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G011082P04AtanMagnitude = N3.frac (32141344688280548611) (4890640646875000000) := rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32141344688280548611 : Int) * 4890640646875000000 = (32141344688280548611 : Int) * 4890640646875000000 := rfl
  have hBridge11 : q11EdgeS003G011082P04AtanArgument = q11EdgeS003G011082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G011082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G011082P04AtanMagnitude = q11EdgeS003G011082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G011082P04AtanMagnitude = N3.frac (32141344688280548611) (4890640646875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (1 : Int) * 4890640646875000000 < (32141344688280548611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27250704041405548610 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G011082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32141344688280548611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32141344688280548611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4890640646875000000 * (32141344688280548611 : Int) = (4890640646875000000 : Int) * 1 * (32141344688280548611 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G011082P04AtanMagnitude) = N3.frac (4890640646875000000) (32141344688280548611) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G011082P04AtanReduced = N3.frac (4890640646875000000) (32141344688280548611) := rfl
  have hInt14 : (32141344688280548611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (32141344688280548611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4890640646875000000 : Int) * 32141344688280548611 = (4890640646875000000 : Int) * 32141344688280548611 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G011082P04AtanMagnitude) = q11EdgeS003G011082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G011082P04AtanIndex_exact : atIdx q11EdgeS003G011082P04AtanReduced = q11EdgeS003G011082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G011082P04AtanReduced = N3.frac (4890640646875000000) (32141344688280548611) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (32141344688280548611 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32141344688280548610 rfl
  have hInt12 : (1 : Int) * 32141344688280548611 ≤ (4890640646875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6983780486719451389 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G011082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (32141344688280548611 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32141344688280548610 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (4890640646875000000 : Int) * 8 < (3 : Int) * 32141344688280548611 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57298908889841645832 rfl
  have hBridge25 : q11EdgeS003G011082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G011082P04AtanIndex]
theorem q11EdgeS003G011082P04AtanRatio_exact : (q11EdgeS003G011082P04AtanReduced - (q11EdgeS003G011082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G011082P04AtanReduced * ((q11EdgeS003G011082P04AtanIndex : Rat) / 4)) = q11EdgeS003G011082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G011082P04AtanReduced = N3.frac (4890640646875000000) (32141344688280548611) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G011082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G011082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G011082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G011082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (32141344688280548611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (128565378753122194444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4890640646875000000 : Int) * 4 - (1 : Int) * 32141344688280548611) * (128565378753122194444 : Int) = (-12578782100780548611 : Int) * 32141344688280548611 * 4 := rfl
  have hBridge16 : (q11EdgeS003G011082P04AtanReduced - ((q11EdgeS003G011082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-12578782100780548611) (128565378753122194444) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (32141344688280548611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32141344688280548611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4890640646875000000 : Int) * (1 : Int) * (32141344688280548611 : Int) = (1222660161718750000 : Int) * 32141344688280548611 * 4 := rfl
  have hBridge22 : (q11EdgeS003G011082P04AtanReduced * ((q11EdgeS003G011082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1222660161718750000) (32141344688280548611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32141344688280548611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32141344688280548611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 32141344688280548611 + (1222660161718750000 : Int) * 1) * (32141344688280548611 : Int) = (33364004849999298611 : Int) * 1 * 32141344688280548611 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G011082P04AtanReduced * ((q11EdgeS003G011082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (33364004849999298611) (32141344688280548611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (128565378753122194444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32141344688280548611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (133456019399997194444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33364004849999298611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-12578782100780548611 : Int) * 32141344688280548611 * (133456019399997194444 : Int) = (-12578782100780548611 : Int) * 128565378753122194444 * (33364004849999298611 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082P04AtanReduced - ((q11EdgeS003G011082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082P04AtanReduced * ((q11EdgeS003G011082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-12578782100780548611) (133456019399997194444) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G011082P04AtanRatio = N3.frac (-12578782100780548611) (133456019399997194444) := rfl
  have hInt35 : (133456019399997194444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (133456019399997194444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-12578782100780548611 : Int) * 133456019399997194444 = (-12578782100780548611 : Int) * 133456019399997194444 := rfl
  have hBridge38 : ((q11EdgeS003G011082P04AtanReduced - ((q11EdgeS003G011082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082P04AtanReduced * ((q11EdgeS003G011082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G011082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G011082P04AtanDown_exact : rdn q11EdgeS003G011082P04AtanRatio = q11EdgeS003G011082P04AtanDown := by
  have hBridge1 : q11EdgeS003G011082P04AtanRatio = N3.frac (-12578782100780548611) (133456019399997194444) := rfl
  have hInt2 : 0 < (133456019399997194444 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-103633520956 : Int) * 133456019399997194444 ≤ (-12578782100780548611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125117913314574949328 rfl
  have hInt4 : (-12578782100780548611 : Int) * 1099511627776 < ((-103633520956 : Int)+1) * 133456019399997194444 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8338106085422245115 rfl
  have hBridge5 : (rdn q11EdgeS003G011082P04AtanRatio) = N3.frac (-103633520956) 1099511627776 := root129_rdn_cert (-103633520956 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082P04AtanDown = N3.frac (-25908380239) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103633520956 : Int) * 274877906944 = (-25908380239 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G011082P04AtanRatio) = q11EdgeS003G011082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G011082P04AtanUp_exact : rup q11EdgeS003G011082P04AtanRatio = q11EdgeS003G011082P04AtanUp := by
  have hBridge1 : q11EdgeS003G011082P04AtanRatio = N3.frac (-12578782100780548611) (133456019399997194444) := rfl
  have hInt2 : 0 < (133456019399997194444 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-103633520955 : Int)-1) * 133456019399997194444 < (-12578782100780548611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125117913314574949327 rfl
  have hInt4 : (-12578782100780548611 : Int) * 1099511627776 ≤ (-103633520955 : Int) * 133456019399997194444 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8338106085422245116 rfl
  have hBridge5 : (rup q11EdgeS003G011082P04AtanRatio) = N3.frac (-103633520955) 1099511627776 := root129_rup_cert (-103633520955 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082P04AtanUp = N3.frac (-103633520955) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103633520955 : Int) * 1099511627776 = (-103633520955 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G011082P04AtanRatio) = q11EdgeS003G011082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G011082P04AtanH0 : Rat := ((1215408886695011856657363308613231672967156837269523159562136446374054618801445957777372011572176401702829871012351859 : Rat) / (495 * 2 ^ 380))
def q11EdgeS003G011082P04AtanH1 : Rat := ((5349290443869176708532898703421100695181491371486314632273475760996717584298367259213071207341 : Rat) / (495 * 2 ^ 304))
def q11EdgeS003G011082P04AtanH2 : Rat := ((42435428225442656343361390446700967261940979039627856141344943663220019 : Rat) / (495 * 2 ^ 228))
def q11EdgeS003G011082P04AtanH3 : Rat := ((561313203446034143201969702284423431966525973375 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G011082P04AtanH4 : Rat := ((825095303485580106336407 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G011082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082P04AtanP1 : Rat := ((671244166608605697121 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G011082P04AtanP2 : Rat := ((450568731206081603544069386740138387688641 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G011082P04AtanP3 : Rat := ((302441632478323116855483261188267544130823372829664319698102561 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G011082P04AtanP4 : Rat := ((203012181540658214225062519638199752231794821310353477180428569019193047398360426881 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G011082P04AtanP5 : Rat := ((136270742609654088369158727566041147982453066422068209759802111008182769839381362349896369240330152709601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G011082P04AtanP6 : Rat := ((91470941056153072398991135443268085685796083638655750620798368348203882249547999299977375789486849443826717215789103674758721 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G011082P04AtanH6_exact : hsum (-q11EdgeS003G011082P04AtanDown ^ 2) 6 0 = q11EdgeS003G011082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G011082P04AtanDown = N3.frac (-25908380239) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25908380239 : Int) * (-25908380239 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (671244166608605697121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P04AtanDown ^ 2) = (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) := pow_two q11EdgeS003G011082P04AtanDown
  have hBridge8 : (q11EdgeS003G011082P04AtanDown ^ 2) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P04AtanDown ^ 2)) = N3.frac (-671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G011082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G011082P04AtanH5_exact : hsum (-q11EdgeS003G011082P04AtanDown ^ 2) 5 1 = q11EdgeS003G011082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G011082P04AtanDown = N3.frac (-25908380239) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25908380239 : Int) * (-25908380239 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (671244166608605697121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P04AtanDown ^ 2) = (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) := pow_two q11EdgeS003G011082P04AtanDown
  have hBridge8 : (q11EdgeS003G011082P04AtanDown ^ 2) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P04AtanDown ^ 2)) = N3.frac (-671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-671244166608605697121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P04AtanDown ^ 2)) * q11EdgeS003G011082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082P04AtanDown ^ 2)) * q11EdgeS003G011082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082P04AtanDown ^ 2)) * q11EdgeS003G011082P04AtanH6)) = q11EdgeS003G011082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P04AtanDown ^ 2) 5 0 q11EdgeS003G011082P04AtanH6 q11EdgeS003G011082P04AtanH5 q11EdgeS003G011082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_715f291145c440a9 : q11EdgeS003G011082P04AtanH4 = N3.frac (825095303485580106336407) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G011082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P04AtanH4_exact : hsum (-q11EdgeS003G011082P04AtanDown ^ 2) 4 2 = q11EdgeS003G011082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G011082P04AtanDown = N3.frac (-25908380239) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25908380239 : Int) * (-25908380239 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (671244166608605697121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P04AtanDown ^ 2) = (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) := pow_two q11EdgeS003G011082P04AtanDown
  have hBridge8 : (q11EdgeS003G011082P04AtanDown ^ 2) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P04AtanDown ^ 2)) = N3.frac (-671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P04AtanH4 = N3.frac (825095303485580106336407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_715f291145c440a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-671244166608605697121 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-671244166608605697121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P04AtanDown ^ 2)) * q11EdgeS003G011082P04AtanH5) = N3.frac (-671244166608605697121) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-671244166608605697121 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825095303485580106336407 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082P04AtanDown ^ 2)) * q11EdgeS003G011082P04AtanH5)) = N3.frac (825095303485580106336407) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825095303485580106336407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825095303485580106336407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082P04AtanDown ^ 2)) * q11EdgeS003G011082P04AtanH5)) = q11EdgeS003G011082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P04AtanDown ^ 2) 4 1 q11EdgeS003G011082P04AtanH5 q11EdgeS003G011082P04AtanH4 q11EdgeS003G011082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2a2b11993e1b4834 : q11EdgeS003G011082P04AtanH3 = N3.frac (561313203446034143201969702284423431966525973375) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G011082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P04AtanH3_exact : hsum (-q11EdgeS003G011082P04AtanDown ^ 2) 3 3 = q11EdgeS003G011082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G011082P04AtanDown = N3.frac (-25908380239) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25908380239 : Int) * (-25908380239 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (671244166608605697121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P04AtanDown ^ 2) = (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) := pow_two q11EdgeS003G011082P04AtanDown
  have hBridge8 : (q11EdgeS003G011082P04AtanDown ^ 2) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P04AtanDown ^ 2)) = N3.frac (-671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P04AtanH3 = N3.frac (561313203446034143201969702284423431966525973375) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2a2b11993e1b4834
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P04AtanH4 = N3.frac (825095303485580106336407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_715f291145c440a9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-671244166608605697121 : Int) * (825095303485580106336407 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-553840409360852813873077373939520291577384247 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P04AtanDown ^ 2)) * q11EdgeS003G011082P04AtanH4) = N3.frac (-553840409360852813873077373939520291577384247) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-553840409360852813873077373939520291577384247 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561313203446034143201969702284423431966525973375 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082P04AtanDown ^ 2)) * q11EdgeS003G011082P04AtanH4)) = N3.frac (561313203446034143201969702284423431966525973375) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561313203446034143201969702284423431966525973375 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561313203446034143201969702284423431966525973375 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082P04AtanDown ^ 2)) * q11EdgeS003G011082P04AtanH4)) = q11EdgeS003G011082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P04AtanDown ^ 2) 3 2 q11EdgeS003G011082P04AtanH4 q11EdgeS003G011082P04AtanH3 q11EdgeS003G011082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_873689385a9cab99 : q11EdgeS003G011082P04AtanH2 = N3.frac (42435428225442656343361390446700967261940979039627856141344943663220019) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G011082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P04AtanH2_exact : hsum (-q11EdgeS003G011082P04AtanDown ^ 2) 2 4 = q11EdgeS003G011082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G011082P04AtanDown = N3.frac (-25908380239) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25908380239 : Int) * (-25908380239 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (671244166608605697121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P04AtanDown ^ 2) = (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) := pow_two q11EdgeS003G011082P04AtanDown
  have hBridge8 : (q11EdgeS003G011082P04AtanDown ^ 2) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P04AtanDown ^ 2)) = N3.frac (-671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P04AtanH2 = N3.frac (42435428225442656343361390446700967261940979039627856141344943663220019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_873689385a9cab99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P04AtanH3 = N3.frac (561313203446034143201969702284423431966525973375) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2a2b11993e1b4834
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-671244166608605697121 : Int) * (561313203446034143201969702284423431966525973375 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-53825459064791418278232290227625545020051545135282133744634994307625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P04AtanDown ^ 2)) * q11EdgeS003G011082P04AtanH3) = N3.frac (-53825459064791418278232290227625545020051545135282133744634994307625) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-53825459064791418278232290227625545020051545135282133744634994307625 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42435428225442656343361390446700967261940979039627856141344943663220019 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082P04AtanDown ^ 2)) * q11EdgeS003G011082P04AtanH3)) = N3.frac (42435428225442656343361390446700967261940979039627856141344943663220019) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42435428225442656343361390446700967261940979039627856141344943663220019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42435428225442656343361390446700967261940979039627856141344943663220019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082P04AtanDown ^ 2)) * q11EdgeS003G011082P04AtanH3)) = q11EdgeS003G011082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P04AtanDown ^ 2) 2 3 q11EdgeS003G011082P04AtanH3 q11EdgeS003G011082P04AtanH2 q11EdgeS003G011082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e831c450c0f0dda5 : q11EdgeS003G011082P04AtanH1 = N3.frac (5349290443869176708532898703421100695181491371486314632273475760996717584298367259213071207341) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G011082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P04AtanH1_exact : hsum (-q11EdgeS003G011082P04AtanDown ^ 2) 1 5 = q11EdgeS003G011082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G011082P04AtanDown = N3.frac (-25908380239) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25908380239 : Int) * (-25908380239 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (671244166608605697121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P04AtanDown ^ 2) = (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) := pow_two q11EdgeS003G011082P04AtanDown
  have hBridge8 : (q11EdgeS003G011082P04AtanDown ^ 2) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P04AtanDown ^ 2)) = N3.frac (-671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P04AtanH1 = N3.frac (5349290443869176708532898703421100695181491371486314632273475760996717584298367259213071207341) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e831c450c0f0dda5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P04AtanH2 = N3.frac (42435428225442656343361390446700967261940979039627856141344943663220019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_873689385a9cab99
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-671244166608605697121 : Int) * (42435428225442656343361390446700967261940979039627856141344943663220019 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-28484533653866559215797913979657649994385187791757069405935025298849047076841645111097865299 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P04AtanDown ^ 2)) * q11EdgeS003G011082P04AtanH2) = N3.frac (-28484533653866559215797913979657649994385187791757069405935025298849047076841645111097865299) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-28484533653866559215797913979657649994385187791757069405935025298849047076841645111097865299 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5349290443869176708532898703421100695181491371486314632273475760996717584298367259213071207341 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082P04AtanDown ^ 2)) * q11EdgeS003G011082P04AtanH2)) = N3.frac (5349290443869176708532898703421100695181491371486314632273475760996717584298367259213071207341) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5349290443869176708532898703421100695181491371486314632273475760996717584298367259213071207341 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5349290443869176708532898703421100695181491371486314632273475760996717584298367259213071207341 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082P04AtanDown ^ 2)) * q11EdgeS003G011082P04AtanH2)) = q11EdgeS003G011082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P04AtanDown ^ 2) 1 4 q11EdgeS003G011082P04AtanH2 q11EdgeS003G011082P04AtanH1 q11EdgeS003G011082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fd0c941f2726ba8a : q11EdgeS003G011082P04AtanH0 = N3.frac (1215408886695011856657363308613231672967156837269523159562136446374054618801445957777372011572176401702829871012351859) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G011082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P04AtanH0_exact : hsum (-q11EdgeS003G011082P04AtanDown ^ 2) 0 6 = q11EdgeS003G011082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G011082P04AtanDown = N3.frac (-25908380239) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25908380239 : Int) * (-25908380239 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (671244166608605697121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P04AtanDown ^ 2) = (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) := pow_two q11EdgeS003G011082P04AtanDown
  have hBridge8 : (q11EdgeS003G011082P04AtanDown ^ 2) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P04AtanDown ^ 2)) = N3.frac (-671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P04AtanH0 = N3.frac (1215408886695011856657363308613231672967156837269523159562136446374054618801445957777372011572176401702829871012351859) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fd0c941f2726ba8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P04AtanH1 = N3.frac (5349290443869176708532898703421100695181491371486314632273475760996717584298367259213071207341) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e831c450c0f0dda5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-671244166608605697121 : Int) * (5349290443869176708532898703421100695181491371486314632273475760996717584298367259213071207341 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-3590680005942343972519494484961379127497596410501596727513880819797398504248995513256850688325675934625182437765261 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P04AtanDown ^ 2)) * q11EdgeS003G011082P04AtanH1) = N3.frac (-3590680005942343972519494484961379127497596410501596727513880819797398504248995513256850688325675934625182437765261) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-3590680005942343972519494484961379127497596410501596727513880819797398504248995513256850688325675934625182437765261 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1215408886695011856657363308613231672967156837269523159562136446374054618801445957777372011572176401702829871012351859 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082P04AtanDown ^ 2)) * q11EdgeS003G011082P04AtanH1)) = N3.frac (1215408886695011856657363308613231672967156837269523159562136446374054618801445957777372011572176401702829871012351859) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1215408886695011856657363308613231672967156837269523159562136446374054618801445957777372011572176401702829871012351859 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1215408886695011856657363308613231672967156837269523159562136446374054618801445957777372011572176401702829871012351859 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082P04AtanDown ^ 2)) * q11EdgeS003G011082P04AtanH1)) = q11EdgeS003G011082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P04AtanDown ^ 2) 0 5 q11EdgeS003G011082P04AtanH1 q11EdgeS003G011082P04AtanH0 q11EdgeS003G011082P04AtanH1_exact hBridge33
theorem q11EdgeS003G011082P04AtanP0_exact : (q11EdgeS003G011082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G011082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G011082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_674466ecfadc1670 : q11EdgeS003G011082P04AtanP1 = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G011082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P04AtanP1_exact : (q11EdgeS003G011082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G011082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G011082P04AtanP1 = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_674466ecfadc1670
  have hBridge2 : q11EdgeS003G011082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082P04AtanDown = N3.frac (-25908380239) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25908380239 : Int) * (-25908380239 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (671244166608605697121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P04AtanDown ^ 2) = (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) := pow_two q11EdgeS003G011082P04AtanDown
  have hBridge10 : (q11EdgeS003G011082P04AtanDown ^ 2) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (671244166608605697121 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (671244166608605697121 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P04AtanP0 * (q11EdgeS003G011082P04AtanDown ^ 2)) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (671244166608605697121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (671244166608605697121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P04AtanP0 * (q11EdgeS003G011082P04AtanDown ^ 2)) = q11EdgeS003G011082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P04AtanDown ^ 2) 0 q11EdgeS003G011082P04AtanP0 q11EdgeS003G011082P04AtanP1 q11EdgeS003G011082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a778a9619e6e264f : q11EdgeS003G011082P04AtanP2 = N3.frac (450568731206081603544069386740138387688641) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G011082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P04AtanP2_exact : (q11EdgeS003G011082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G011082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G011082P04AtanP2 = N3.frac (450568731206081603544069386740138387688641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a778a9619e6e264f
  have hBridge2 : q11EdgeS003G011082P04AtanP1 = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_674466ecfadc1670
  have hBridge3 : q11EdgeS003G011082P04AtanDown = N3.frac (-25908380239) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25908380239 : Int) * (-25908380239 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (671244166608605697121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P04AtanDown ^ 2) = (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) := pow_two q11EdgeS003G011082P04AtanDown
  have hBridge10 : (q11EdgeS003G011082P04AtanDown ^ 2) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (671244166608605697121 : Int) * (671244166608605697121 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (450568731206081603544069386740138387688641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P04AtanP1 * (q11EdgeS003G011082P04AtanDown ^ 2)) = N3.frac (450568731206081603544069386740138387688641) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (450568731206081603544069386740138387688641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (450568731206081603544069386740138387688641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P04AtanP1 * (q11EdgeS003G011082P04AtanDown ^ 2)) = q11EdgeS003G011082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P04AtanDown ^ 2) 1 q11EdgeS003G011082P04AtanP1 q11EdgeS003G011082P04AtanP2 q11EdgeS003G011082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_821fbd06149f9fa3 : q11EdgeS003G011082P04AtanP3 = N3.frac (302441632478323116855483261188267544130823372829664319698102561) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G011082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P04AtanP3_exact : (q11EdgeS003G011082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G011082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G011082P04AtanP3 = N3.frac (302441632478323116855483261188267544130823372829664319698102561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_821fbd06149f9fa3
  have hBridge2 : q11EdgeS003G011082P04AtanP2 = N3.frac (450568731206081603544069386740138387688641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a778a9619e6e264f
  have hBridge3 : q11EdgeS003G011082P04AtanDown = N3.frac (-25908380239) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25908380239 : Int) * (-25908380239 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (671244166608605697121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P04AtanDown ^ 2) = (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) := pow_two q11EdgeS003G011082P04AtanDown
  have hBridge10 : (q11EdgeS003G011082P04AtanDown ^ 2) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (450568731206081603544069386740138387688641 : Int) * (671244166608605697121 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (302441632478323116855483261188267544130823372829664319698102561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P04AtanP2 * (q11EdgeS003G011082P04AtanDown ^ 2)) = N3.frac (302441632478323116855483261188267544130823372829664319698102561) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (302441632478323116855483261188267544130823372829664319698102561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (302441632478323116855483261188267544130823372829664319698102561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P04AtanP2 * (q11EdgeS003G011082P04AtanDown ^ 2)) = q11EdgeS003G011082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P04AtanDown ^ 2) 2 q11EdgeS003G011082P04AtanP2 q11EdgeS003G011082P04AtanP3 q11EdgeS003G011082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e366f073b755971d : q11EdgeS003G011082P04AtanP4 = N3.frac (203012181540658214225062519638199752231794821310353477180428569019193047398360426881) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G011082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P04AtanP4_exact : (q11EdgeS003G011082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G011082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G011082P04AtanP4 = N3.frac (203012181540658214225062519638199752231794821310353477180428569019193047398360426881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e366f073b755971d
  have hBridge2 : q11EdgeS003G011082P04AtanP3 = N3.frac (302441632478323116855483261188267544130823372829664319698102561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_821fbd06149f9fa3
  have hBridge3 : q11EdgeS003G011082P04AtanDown = N3.frac (-25908380239) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25908380239 : Int) * (-25908380239 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (671244166608605697121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P04AtanDown ^ 2) = (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) := pow_two q11EdgeS003G011082P04AtanDown
  have hBridge10 : (q11EdgeS003G011082P04AtanDown ^ 2) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (302441632478323116855483261188267544130823372829664319698102561 : Int) * (671244166608605697121 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (203012181540658214225062519638199752231794821310353477180428569019193047398360426881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P04AtanP3 * (q11EdgeS003G011082P04AtanDown ^ 2)) = N3.frac (203012181540658214225062519638199752231794821310353477180428569019193047398360426881) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (203012181540658214225062519638199752231794821310353477180428569019193047398360426881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (203012181540658214225062519638199752231794821310353477180428569019193047398360426881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P04AtanP3 * (q11EdgeS003G011082P04AtanDown ^ 2)) = q11EdgeS003G011082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P04AtanDown ^ 2) 3 q11EdgeS003G011082P04AtanP3 q11EdgeS003G011082P04AtanP4 q11EdgeS003G011082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b623e66ef2f3450b : q11EdgeS003G011082P04AtanP5 = N3.frac (136270742609654088369158727566041147982453066422068209759802111008182769839381362349896369240330152709601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G011082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P04AtanP5_exact : (q11EdgeS003G011082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G011082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G011082P04AtanP5 = N3.frac (136270742609654088369158727566041147982453066422068209759802111008182769839381362349896369240330152709601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b623e66ef2f3450b
  have hBridge2 : q11EdgeS003G011082P04AtanP4 = N3.frac (203012181540658214225062519638199752231794821310353477180428569019193047398360426881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e366f073b755971d
  have hBridge3 : q11EdgeS003G011082P04AtanDown = N3.frac (-25908380239) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25908380239 : Int) * (-25908380239 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (671244166608605697121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P04AtanDown ^ 2) = (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) := pow_two q11EdgeS003G011082P04AtanDown
  have hBridge10 : (q11EdgeS003G011082P04AtanDown ^ 2) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (203012181540658214225062519638199752231794821310353477180428569019193047398360426881 : Int) * (671244166608605697121 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (136270742609654088369158727566041147982453066422068209759802111008182769839381362349896369240330152709601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P04AtanP4 * (q11EdgeS003G011082P04AtanDown ^ 2)) = N3.frac (136270742609654088369158727566041147982453066422068209759802111008182769839381362349896369240330152709601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (136270742609654088369158727566041147982453066422068209759802111008182769839381362349896369240330152709601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (136270742609654088369158727566041147982453066422068209759802111008182769839381362349896369240330152709601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P04AtanP4 * (q11EdgeS003G011082P04AtanDown ^ 2)) = q11EdgeS003G011082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P04AtanDown ^ 2) 4 q11EdgeS003G011082P04AtanP4 q11EdgeS003G011082P04AtanP5 q11EdgeS003G011082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a2f16f4f17e41672 : q11EdgeS003G011082P04AtanP6 = N3.frac (91470941056153072398991135443268085685796083638655750620798368348203882249547999299977375789486849443826717215789103674758721) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G011082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P04AtanP6_exact : (q11EdgeS003G011082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G011082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G011082P04AtanP6 = N3.frac (91470941056153072398991135443268085685796083638655750620798368348203882249547999299977375789486849443826717215789103674758721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a2f16f4f17e41672
  have hBridge2 : q11EdgeS003G011082P04AtanP5 = N3.frac (136270742609654088369158727566041147982453066422068209759802111008182769839381362349896369240330152709601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b623e66ef2f3450b
  have hBridge3 : q11EdgeS003G011082P04AtanDown = N3.frac (-25908380239) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25908380239 : Int) * (-25908380239 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (671244166608605697121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P04AtanDown ^ 2) = (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanDown) := pow_two q11EdgeS003G011082P04AtanDown
  have hBridge10 : (q11EdgeS003G011082P04AtanDown ^ 2) = N3.frac (671244166608605697121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (136270742609654088369158727566041147982453066422068209759802111008182769839381362349896369240330152709601 : Int) * (671244166608605697121 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (91470941056153072398991135443268085685796083638655750620798368348203882249547999299977375789486849443826717215789103674758721 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P04AtanP5 * (q11EdgeS003G011082P04AtanDown ^ 2)) = N3.frac (91470941056153072398991135443268085685796083638655750620798368348203882249547999299977375789486849443826717215789103674758721) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91470941056153072398991135443268085685796083638655750620798368348203882249547999299977375789486849443826717215789103674758721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (91470941056153072398991135443268085685796083638655750620798368348203882249547999299977375789486849443826717215789103674758721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P04AtanP5 * (q11EdgeS003G011082P04AtanDown ^ 2)) = q11EdgeS003G011082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P04AtanDown ^ 2) 5 q11EdgeS003G011082P04AtanP5 q11EdgeS003G011082P04AtanP6 q11EdgeS003G011082P04AtanP5_exact hBridge19
def q11EdgeS003G011082P04AtanSeries : QI := ⟨((-30930411112631651739417599724710758303008424469947805921301718186114366188633234871975842204061973196436885330956507001307160783724455896033935456419073 : Rat) / (6435 * 2 ^ 494)), ((-30930411112329964313921212032557126639293344688536608637680089049700788736618053499510543303790086609631638040183022564230590867406994750980259975316223 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS003G011082P04AtanShifted : QI := ⟨((4739686907543884807935393030823618459973107095653382367622659420320152630965645116985913509408979403961315234620191722788895135119569951787873601052479701316789370063 : Rat) / (613689422607421875 * 2 ^ 494)), ((4739686907572655962926032344016963190625729761726954745842044042689923635835615152159175228720945261522074291274372890980674370525848340582122683978884095538983830321 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS003G011082P04AtanPositive : QI := ⟨((44564791981408381794242823978461855823994695287875874297273380911078621655811064769945996510695277973877897453564948599737599268003018289799869715668128138500588731599 : Rat) / (613689422607421875 * 2 ^ 494)), ((44564791981437152949390404322290227195342166220931626559691923572886276171273055703831674379533065642106423461572360790073233865141845519362339171434346752378611139377 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS003G011082P04AtanValue : QI := ⟨((390270049001 : Rat) / 274877906944), ((780540098003 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2bbf69eff93a8b9c : q11EdgeS003G011082P04AtanSeries.lo = N3.frac (-30930411112631651739417599724710758303008424469947805921301718186114366188633234871975842204061973196436885330956507001307160783724455896033935456419073) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4aafbb6adc6f73fd : q11EdgeS003G011082P04AtanSeries.hi = N3.frac (-30930411112329964313921212032557126639293344688536608637680089049700788736618053499510543303790086609631638040183022564230590867406994750980259975316223) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P04AtanSeries_exact : atser q11EdgeS003G011082P04AtanRatio = q11EdgeS003G011082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G011082P04AtanRatio q11EdgeS003G011082P04AtanDown q11EdgeS003G011082P04AtanUp q11EdgeS003G011082P04AtanH0 q11EdgeS003G011082P04AtanP6 q11EdgeS003G011082P04AtanSeries
    q11EdgeS003G011082P04AtanDown_exact q11EdgeS003G011082P04AtanUp_exact q11EdgeS003G011082P04AtanH0_exact q11EdgeS003G011082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P04AtanDown = N3.frac (-25908380239) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G011082P04AtanUp = N3.frac (-103633520955) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G011082P04AtanH0 = N3.frac (1215408886695011856657363308613231672967156837269523159562136446374054618801445957777372011572176401702829871012351859) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fd0c941f2726ba8a
  have hBridge7 : q11EdgeS003G011082P04AtanP6 = N3.frac (91470941056153072398991135443268085685796083638655750620798368348203882249547999299977375789486849443826717215789103674758721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a2f16f4f17e41672
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-25908380239 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25908380238 rfl
  have hBridge11 : q11EdgeS003G011082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-25908380239 : Int) * (1215408886695011856657363308613231672967156837269523159562136446374054618801445957777372011572176401702829871012351859 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (-31489275582354035206892332138718709969831196698727452544152499799859239888062060317105693385968254408099723380515335828630514301 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanH0) = N3.frac (-31489275582354035206892332138718709969831196698727452544152499799859239888062060317105693385968254408099723380515335828630514301) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G011082P04AtanDown) = N3.frac (25908380239) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-25908380239) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (25908380239 : Int) * (91470941056153072398991135443268085685796083638655750620798368348203882249547999299977375789486849443826717215789103674758721 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2369863921701970050301158257054539376761238016327339865907604428916048534017272251745519676051418114080808260853791512438641130249314319 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G011082P04AtanDown) * q11EdgeS003G011082P04AtanP6) = N3.frac (2369863921701970050301158257054539376761238016327339865907604428916048534017272251745519676051418114080808260853791512438641130249314319) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2369863921701970050301158257054539376761238016327339865907604428916048534017272251745519676051418114080808260853791512438641130249314319 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2369863921701970050301158257054539376761238016327339865907604428916048534017272251745519676051418114080808260853791512438641130249314319 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G011082P04AtanDown) * q11EdgeS003G011082P04AtanP6) / (13 : Rat)) = N3.frac (2369863921701970050301158257054539376761238016327339865907604428916048534017272251745519676051418114080808260853791512438641130249314319) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-31489275582354035206892332138718709969831196698727452544152499799859239888062060317105693385968254408099723380515335828630514301 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2369863921701970050301158257054539376761238016327339865907604428916048534017272251745519676051418114080808260853791512438641130249314319 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-30930411112631651739417599724710758303008424469947805921301718186114366188633234871975842204061973196436885330956507001307160783724455896033935456419073 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanH0) - (((-q11EdgeS003G011082P04AtanDown) * q11EdgeS003G011082P04AtanP6) / (13 : Rat))) = N3.frac (-30930411112631651739417599724710758303008424469947805921301718186114366188633234871975842204061973196436885330956507001307160783724455896033935456419073) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-31489275582354035206892332138718709969831196698727452544152499799859239888062060317105693385968254408099723380515335828630514301 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2369863921701970050301158257054539376761238016327339865907604428916048534017272251745519676051418114080808260853791512438641130249314319 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-30930411112629305574135114774360960156333940475964812295665554119647117660248607983927165104532745131957594427023567001128915530127141641314988635243263 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanH0) + (((-q11EdgeS003G011082P04AtanDown) * q11EdgeS003G011082P04AtanP6) / (13 : Rat))) = N3.frac (-30930411112629305574135114774360960156333940475964812295665554119647117660248607983927165104532745131957594427023567001128915530127141641314988635243263) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-103633520955 : Int) * 274877906944 - (-25908380239 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G011082P04AtanUp - q11EdgeS003G011082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-30930411112629305574135114774360960156333940475964812295665554119647117660248607983927165104532745131957594427023567001128915530127141641314988635243263 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-30930411112329964313921212032557126639293344688536608637680089049700788736618053499510543303790086609631638040183022564230590867406994750980259975316223 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanH0) + (((-q11EdgeS003G011082P04AtanDown) * q11EdgeS003G011082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G011082P04AtanUp - q11EdgeS003G011082P04AtanDown)) = N3.frac (-30930411112329964313921212032557126639293344688536608637680089049700788736618053499510543303790086609631638040183022564230590867406994750980259975316223) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G011082P04AtanSeries.lo = N3.frac (-30930411112631651739417599724710758303008424469947805921301718186114366188633234871975842204061973196436885330956507001307160783724455896033935456419073) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2bbf69eff93a8b9c
  have hBridge53 : q11EdgeS003G011082P04AtanSeries.hi = N3.frac (-30930411112329964313921212032557126639293344688536608637680089049700788736618053499510543303790086609631638040183022564230590867406994750980259975316223) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4aafbb6adc6f73fd
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-30930411112631651739417599724710758303008424469947805921301718186114366188633234871975842204061973196436885330956507001307160783724455896033935456419073 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-30930411112631651739417599724710758303008424469947805921301718186114366188633234871975842204061973196436885330956507001307160783724455896033935456419073 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanH0) - (((-q11EdgeS003G011082P04AtanDown) * q11EdgeS003G011082P04AtanP6) / (13 : Rat))) = q11EdgeS003G011082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-30930411112329964313921212032557126639293344688536608637680089049700788736618053499510543303790086609631638040183022564230590867406994750980259975316223 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-30930411112329964313921212032557126639293344688536608637680089049700788736618053499510543303790086609631638040183022564230590867406994750980259975316223 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G011082P04AtanDown * q11EdgeS003G011082P04AtanH0) + (((-q11EdgeS003G011082P04AtanDown) * q11EdgeS003G011082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G011082P04AtanUp - q11EdgeS003G011082P04AtanDown)) = q11EdgeS003G011082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b0d47bcbbe8202b5 : q11EdgeS003G011082P04AtanShifted.lo = N3.frac (4739686907543884807935393030823618459973107095653382367622659420320152630965645116985913509408979403961315234620191722788895135119569951787873601052479701316789370063) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b1562c304d87f2d : q11EdgeS003G011082P04AtanShifted.hi = N3.frac (4739686907572655962926032344016963190625729761726954745842044042689923635835615152159175228720945261522074291274372890980674370525848340582122683978884095538983830321) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P04AtanShifted_exact : atanS q11EdgeS003G011082P04AtanReduced = q11EdgeS003G011082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G011082P04AtanReduced q11EdgeS003G011082P04AtanRatio q11EdgeS003G011082P04AtanIndex q11EdgeS003G011082P04AtanSeries q11EdgeS003G011082P04AtanShifted
    q11EdgeS003G011082P04AtanIndex_exact q11EdgeS003G011082P04AtanRatio_exact q11EdgeS003G011082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G011082P04AtanSeries.lo = N3.frac (-30930411112631651739417599724710758303008424469947805921301718186114366188633234871975842204061973196436885330956507001307160783724455896033935456419073) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2bbf69eff93a8b9c
  have hBridge9 : q11EdgeS003G011082P04AtanSeries.hi = N3.frac (-30930411112329964313921212032557126639293344688536608637680089049700788736618053499510543303790086609631638040183022564230590867406994750980259975316223) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4aafbb6adc6f73fd
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-30930411112631651739417599724710758303008424469947805921301718186114366188633234871975842204061973196436885330956507001307160783724455896033935456419073 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (4739686907543884807935393030823618459973107095653382367622659420320152630965645116985913509408979403961315234620191722788895135119569951787873601052479701316789370063 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G011082P04AtanSeries.lo) = N3.frac (4739686907543884807935393030823618459973107095653382367622659420320152630965645116985913509408979403961315234620191722788895135119569951787873601052479701316789370063) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-30930411112329964313921212032557126639293344688536608637680089049700788736618053499510543303790086609631638040183022564230590867406994750980259975316223 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (4739686907572655962926032344016963190625729761726954745842044042689923635835615152159175228720945261522074291274372890980674370525848340582122683978884095538983830321 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G011082P04AtanSeries.hi) = N3.frac (4739686907572655962926032344016963190625729761726954745842044042689923635835615152159175228720945261522074291274372890980674370525848340582122683978884095538983830321) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G011082P04AtanShifted.lo = N3.frac (4739686907543884807935393030823618459973107095653382367622659420320152630965645116985913509408979403961315234620191722788895135119569951787873601052479701316789370063) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b0d47bcbbe8202b5
  have hBridge21 : q11EdgeS003G011082P04AtanShifted.hi = N3.frac (4739686907572655962926032344016963190625729761726954745842044042689923635835615152159175228720945261522074291274372890980674370525848340582122683978884095538983830321) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0b1562c304d87f2d
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (4739686907543884807935393030823618459973107095653382367622659420320152630965645116985913509408979403961315234620191722788895135119569951787873601052479701316789370063 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (4739686907543884807935393030823618459973107095653382367622659420320152630965645116985913509408979403961315234620191722788895135119569951787873601052479701316789370063 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G011082P04AtanSeries.lo) = q11EdgeS003G011082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (4739686907572655962926032344016963190625729761726954745842044042689923635835615152159175228720945261522074291274372890980674370525848340582122683978884095538983830321 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (4739686907572655962926032344016963190625729761726954745842044042689923635835615152159175228720945261522074291274372890980674370525848340582122683978884095538983830321 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G011082P04AtanSeries.hi) = q11EdgeS003G011082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G011082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e07624b8ab60795b : q11EdgeS003G011082P04AtanPositive.lo = N3.frac (44564791981408381794242823978461855823994695287875874297273380911078621655811064769945996510695277973877897453564948599737599268003018289799869715668128138500588731599) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_776ac4998aa19794 : q11EdgeS003G011082P04AtanPositive.hi = N3.frac (44564791981437152949390404322290227195342166220931626559691923572886276171273055703831674379533065642106423461572360790073233865141845519362339171434346752378611139377) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P04AtanPositive_exact : atanP q11EdgeS003G011082P04AtanMagnitude = q11EdgeS003G011082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G011082P04AtanMagnitude q11EdgeS003G011082P04AtanReduced q11EdgeS003G011082P04AtanShifted q11EdgeS003G011082P04AtanPositive
    q11EdgeS003G011082P04AtanReduced_exact q11EdgeS003G011082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P04AtanMagnitude = N3.frac (32141344688280548611) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (1 : Int) * 4890640646875000000 < (32141344688280548611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27250704041405548610 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G011082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G011082P04AtanShifted.lo = N3.frac (4739686907543884807935393030823618459973107095653382367622659420320152630965645116985913509408979403961315234620191722788895135119569951787873601052479701316789370063) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b0d47bcbbe8202b5
  have hBridge24 : q11EdgeS003G011082P04AtanShifted.hi = N3.frac (4739686907572655962926032344016963190625729761726954745842044042689923635835615152159175228720945261522074291274372890980674370525848340582122683978884095538983830321) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0b1562c304d87f2d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (4739686907572655962926032344016963190625729761726954745842044042689923635835615152159175228720945261522074291274372890980674370525848340582122683978884095538983830321 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (44564791981408381794242823978461855823994695287875874297273380911078621655811064769945996510695277973877897453564948599737599268003018289799869715668128138500588731599 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082P04AtanShifted.hi) = N3.frac (44564791981408381794242823978461855823994695287875874297273380911078621655811064769945996510695277973877897453564948599737599268003018289799869715668128138500588731599) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (4739686907543884807935393030823618459973107095653382367622659420320152630965645116985913509408979403961315234620191722788895135119569951787873601052479701316789370063 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (44564791981437152949390404322290227195342166220931626559691923572886276171273055703831674379533065642106423461572360790073233865141845519362339171434346752378611139377 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082P04AtanShifted.lo) = N3.frac (44564791981437152949390404322290227195342166220931626559691923572886276171273055703831674379533065642106423461572360790073233865141845519362339171434346752378611139377) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G011082P04AtanPositive.lo = N3.frac (44564791981408381794242823978461855823994695287875874297273380911078621655811064769945996510695277973877897453564948599737599268003018289799869715668128138500588731599) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e07624b8ab60795b
  have hBridge46 : q11EdgeS003G011082P04AtanPositive.hi = N3.frac (44564791981437152949390404322290227195342166220931626559691923572886276171273055703831674379533065642106423461572360790073233865141845519362339171434346752378611139377) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_776ac4998aa19794
  have hInt47 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (44564791981408381794242823978461855823994695287875874297273380911078621655811064769945996510695277973877897453564948599737599268003018289799869715668128138500588731599 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (44564791981408381794242823978461855823994695287875874297273380911078621655811064769945996510695277973877897453564948599737599268003018289799869715668128138500588731599 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082P04AtanShifted.hi) = q11EdgeS003G011082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (44564791981437152949390404322290227195342166220931626559691923572886276171273055703831674379533065642106423461572360790073233865141845519362339171434346752378611139377 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (44564791981437152949390404322290227195342166220931626559691923572886276171273055703831674379533065642106423461572360790073233865141845519362339171434346752378611139377 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082P04AtanShifted.lo) = q11EdgeS003G011082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G011082P04AtanValue_exact : atanI q11EdgeS003G011082P04AtanArgument = q11EdgeS003G011082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G011082P04AtanArgument q11EdgeS003G011082P04AtanMagnitude q11EdgeS003G011082P04AtanPositive q11EdgeS003G011082P04AtanValue
    q11EdgeS003G011082P04AtanMagnitude_exact q11EdgeS003G011082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P04AtanArgument = N3.frac (32141344688280548611) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (0 : Int) * 4890640646875000000 ≤ (32141344688280548611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32141344688280548611 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G011082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082P04AtanPositive.lo = N3.frac (44564791981408381794242823978461855823994695287875874297273380911078621655811064769945996510695277973877897453564948599737599268003018289799869715668128138500588731599) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e07624b8ab60795b
  have hBridge10 : q11EdgeS003G011082P04AtanPositive.hi = N3.frac (44564791981437152949390404322290227195342166220931626559691923572886276171273055703831674379533065642106423461572360790073233865141845519362339171434346752378611139377) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_776ac4998aa19794
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1561080196004 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) ≤ (44564791981408381794242823978461855823994695287875874297273380911078621655811064769945996510695277973877897453564948599737599268003018289799869715668128138500588731599 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17730826862927823249420421604702219268808926451896235926374422658291463431927478389897861170687760702868934443970544223756689645714101262464718949731092214739657293824 rfl
  have hInt13 : (44564791981408381794242823978461855823994695287875874297273380911078621655811064769945996510695277973877897453564948599737599268003018289799869715668128138500588731599 : Int) * 1099511627776 < ((1561080196004 : Int)+1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13657379264077504889549231791733757571022681435680466192029757084191766473236883743655529099958443725902137902539223929887384922248742668700870554268907785260342706175 rfl
  have hBridge14 : (rdn q11EdgeS003G011082P04AtanPositive.lo) = N3.frac (1561080196004) 1099511627776 := root129_rdn_cert (1561080196004 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1561080196006 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (44564791981437152949390404322290227195342166220931626559691923572886276171273055703831674379533065642106423461572360790073233865141845519362339171434346752378611139377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17976840365234400460925130289561374533953014376326086497804325828058445901159186515359015292647625695478849766779907748166534505614476919094986903025933702531280535551 rfl
  have hInt17 : (44564791981437152949390404322290227195342166220931626559691923572886276171273055703831674379533065642106423461572360790073233865141845519362339171434346752378611139377 : Int) * 1099511627776 ≤ (1561080196006 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13411365761770927678044523106874602305878593511250615620599853914424784004005175618194374977998578733292222579729860405477540062348367012070602600974066297468719464448 rfl
  have hBridge18 : (rup q11EdgeS003G011082P04AtanPositive.hi) = N3.frac (1561080196006) 1099511627776 := root129_rup_cert (1561080196006 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G011082P04AtanValue.lo = N3.frac (390270049001) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G011082P04AtanValue.hi = N3.frac (780540098003) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1561080196004 : Int) * 274877906944 = (390270049001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G011082P04AtanPositive.lo) = q11EdgeS003G011082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1561080196006 : Int) * 549755813888 = (780540098003 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G011082P04AtanPositive.hi) = q11EdgeS003G011082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G011082P04 : EV := ⟨⟨((-63983605005 : Rat) / 137438953472), ((-63983604765 : Rat) / 137438953472)⟩, ⟨((273605981135 : Rat) / 549755813888), ((1094423926899 : Rat) / 2199023255552)⟩, ⟨((390270049001 : Rat) / 274877906944), ((780540098003 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G011082P04AtU_exact : edge q11EdgeS003G011082P04U q11EdgeS003G011082Y = q11EdgeS003G011082P04 := by
  refine q11Edge082_exact q11EdgeS003G011082P04U q11EdgeS003G011082Y q11EdgeS003G011082P04LogArgument q11EdgeS003G011082P04AtanArgument q11EdgeS003G011082P04LogValue q11EdgeS003G011082P04AtanValue q11EdgeS003G011082P04
    q11EdgeS003G011082P04LogArgument_exact q11EdgeS003G011082P04AtanArgument_exact q11EdgeS003G011082P04LogValue_exact q11EdgeS003G011082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P04U = N3.frac (32141344688280548611) (19764773452254445000) := rfl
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
  have hInt18 : (0 : Int) * 19764773452254445000 ≤ (32141344688280548611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32141344688280548611 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G011082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3952954690450889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3952954690450888 rfl
  have hInt22 : (0 : Int) * 3952954690450889 ≤ (978128129375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 978128129375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G011082P04LogValue.lo = N3.frac (273605981135) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G011082P04LogValue.hi = N3.frac (1094423926899) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (273605981135 : Int) * (549755813888 : Int) = (273605981135 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P04LogValue.lo) = N3.frac (273605981135) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1094423926899 : Int) * (2199023255552 : Int) = (1094423926899 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P04LogValue.hi) = N3.frac (1094423926899) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G011082P04AtanValue.lo = N3.frac (390270049001) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G011082P04AtanValue.hi = N3.frac (780540098003) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((273605981135 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-276149832753 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P04LogValue.lo) - (1 : Rat)) = N3.frac (-276149832753) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10865799115556077919440732160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32141344688280548611 : Int) * (-276149832753 : Int) * (10865799115556077919440732160000 : Int) = (-8875826960125198418070736456083 : Int) * 19764773452254445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P04LogValue.lo) - (1 : Rat))) = N3.frac (-8875826960125198418070736456083) (10865799115556077919440732160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (135822488944450973993009152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (978128129375000 : Int) * (390270049001 : Int) * (135822488944450973993009152 : Int) = (47716764122554714688046875 : Int) * 3952954690450889 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G011082Y * q11EdgeS003G011082P04AtanValue.lo) = N3.frac (47716764122554714688046875) (135822488944450973993009152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10865799115556077919440732160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (135822488944450973993009152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10865799115556077919440732160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8875826960125198418070736456083 : Int) * 135822488944450973993009152 + (47716764122554714688046875 : Int) * 10865799115556077919440732160000) * (10865799115556077919440732160000 : Int) = (-5058485830320821243026986456083 : Int) * 10865799115556077919440732160000 * 135822488944450973993009152 := rfl
  have hBridge57 : ((q11EdgeS003G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P04AtanValue.lo)) = N3.frac (-5058485830320821243026986456083) (10865799115556077919440732160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1094423926899 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1104599328653 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1104599328653) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43463196462224311677762928640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (32141344688280548611 : Int) * (-1104599328653 : Int) * (43463196462224311677762928640000 : Int) = (-35503307764679361552629131650983 : Int) * 19764773452254445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P04LogValue.hi) - (1 : Rat))) = N3.frac (-35503307764679361552629131650983) (43463196462224311677762928640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (271644977888901947986018304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (978128129375000 : Int) * (780540098003 : Int) * (271644977888901947986018304 : Int) = (95433528245231695392265625 : Int) * 3952954690450889 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G011082Y * q11EdgeS003G011082P04AtanValue.hi) = N3.frac (95433528245231695392265625) (271644977888901947986018304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43463196462224311677762928640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (271644977888901947986018304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43463196462224311677762928640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-35503307764679361552629131650983 : Int) * 271644977888901947986018304 + (95433528245231695392265625 : Int) * 43463196462224311677762928640000) * (43463196462224311677762928640000 : Int) = (-20233943245442290289866631650983 : Int) * 43463196462224311677762928640000 * 271644977888901947986018304 := rfl
  have hBridge77 : ((q11EdgeS003G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P04AtanValue.hi)) = N3.frac (-20233943245442290289866631650983) (43463196462224311677762928640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10865799115556077919440732160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-511868840040 : Int) * 10865799115556077919440732160000 ≤ (-5058485830320821243026986456083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9470422970262568443798819438592 rfl
  have hInt80 : (-5058485830320821243026986456083 : Int) * 1099511627776 < ((-511868840040 : Int)+1) * 10865799115556077919440732160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1395376145293509475641912721407 rfl
  have hBridge81 : (rdn ((q11EdgeS003G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P04AtanValue.lo))) = N3.frac (-511868840040) 1099511627776 := root129_rdn_cert (-511868840040 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43463196462224311677762928640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-511868838120 : Int)-1) * 43463196462224311677762928640000 < (-20233943245442290289866631650983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20063196094703390924514044936191 rfl
  have hInt84 : (-20233943245442290289866631650983 : Int) * 1099511627776 ≤ (-511868838120 : Int) * 43463196462224311677762928640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23400000367520920753248883703808 rfl
  have hBridge85 : (rup ((q11EdgeS003G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P04AtanValue.hi))) = N3.frac (-511868838120) 1099511627776 := root129_rup_cert (-511868838120 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G011082P04.g.lo = N3.frac (-63983605005) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-511868840040 : Int) * 137438953472 = (-63983605005 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P04AtanValue.lo))) = q11EdgeS003G011082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G011082P04.g.hi = N3.frac (-63983604765) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-511868838120 : Int) * 137438953472 = (-63983604765 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P04AtanValue.hi))) = q11EdgeS003G011082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G011082P04.l.lo = N3.frac (273605981135) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (273605981135 : Int) * 549755813888 = (273605981135 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P04LogValue.lo) = q11EdgeS003G011082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G011082P04.l.hi = N3.frac (1094423926899) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1094423926899 : Int) * 2199023255552 = (1094423926899 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P04LogValue.hi) = q11EdgeS003G011082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G011082P04.a.lo = N3.frac (390270049001) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (390270049001 : Int) * 274877906944 = (390270049001 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G011082P04AtanValue.lo = q11EdgeS003G011082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G011082P04.a.hi = N3.frac (780540098003) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (780540098003 : Int) * 549755813888 = (780540098003 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G011082P04AtanValue.hi = q11EdgeS003G011082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G011082P04_exact : edge (q11EdgeS003G011082X - pinnedEdge 4) q11EdgeS003G011082Y = q11EdgeS003G011082P04 := by
  rw [q11EdgeS003G011082P04U_exact]
  exact q11EdgeS003G011082P04AtU_exact

end Li2Lean.P0.Q11Data
end
