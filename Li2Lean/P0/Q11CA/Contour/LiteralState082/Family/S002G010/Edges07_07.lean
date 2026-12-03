/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G010.Coordinates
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
def q11EdgeS002G010082P07U : Rat := ((1275236152771096987 : Rat) / 1004833631766705625)
def q11EdgeS002G010082P07LogArgument : Rat := ((1651575293682209581698438611360478169 : Rat) / 1009690627529467355741586265406640625)
def q11EdgeS002G010082P07AtanArgument : Rat := ((1275236152771096987 : Rat) / 159210704250000000)
theorem q11EdgeS002G010082P07U_exact : q11EdgeS002G010082X - pinnedEdge 7 = q11EdgeS002G010082P07U := by
  have hBridge1 : q11EdgeS002G010082X = N3.frac (19245391908069126521) (8038669054133645000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1004833631766705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19245391908069126521 : Int) * 32 - (36 : Int) * 8038669054133645000) * (1004833631766705625 : Int) = (1275236152771096987 : Int) * 8038669054133645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G010082X - pinnedEdge 7) = N3.frac (1275236152771096987) (1004833631766705625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G010082P07U = N3.frac (1275236152771096987) (1004833631766705625) := rfl
  have hInt9 : (1004833631766705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1004833631766705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1275236152771096987 : Int) * 1004833631766705625 = (1275236152771096987 : Int) * 1004833631766705625 := rfl
  have hBridge12 : (q11EdgeS002G010082X - pinnedEdge 7) = q11EdgeS002G010082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G010082P07LogArgument_exact : q11EdgeS002G010082P07U ^ 2 + q11EdgeS002G010082Y ^ 2 = q11EdgeS002G010082P07LogArgument := by
  have hBridge1 : q11EdgeS002G010082P07U = N3.frac (1275236152771096987) (1004833631766705625) := rfl
  have hInt2 : (1004833631766705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1004833631766705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009690627529467355741586265406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1275236152771096987 : Int) * (1275236152771096987 : Int) * (1009690627529467355741586265406640625 : Int) = (1626227245334428613635938611360478169 : Int) * 1004833631766705625 * 1004833631766705625 := rfl
  have hBridge6 : (q11EdgeS002G010082P07U * q11EdgeS002G010082P07U) = N3.frac (1626227245334428613635938611360478169) (1009690627529467355741586265406640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P07U ^ 2) = (q11EdgeS002G010082P07U * q11EdgeS002G010082P07U) := pow_two q11EdgeS002G010082P07U
  have hBridge8 : (q11EdgeS002G010082P07U ^ 2) = N3.frac (1626227245334428613635938611360478169) (1009690627529467355741586265406640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt10 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2584808006475436430698460839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (254737126800000 : Int) * (254737126800000 : Int) * (2584808006475436430698460839441 : Int) = (64891003770319278240000000000 : Int) * 1607733810826729 * 1607733810826729 := rfl
  have hBridge14 : (q11EdgeS002G010082Y * q11EdgeS002G010082Y) = N3.frac (64891003770319278240000000000) (2584808006475436430698460839441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G010082Y ^ 2) = (q11EdgeS002G010082Y * q11EdgeS002G010082Y) := pow_two q11EdgeS002G010082Y
  have hBridge16 : (q11EdgeS002G010082Y ^ 2) = N3.frac (64891003770319278240000000000) (2584808006475436430698460839441) := hBridge15.trans hBridge14
  have hInt17 : (1009690627529467355741586265406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2584808006475436430698460839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1009690627529467355741586265406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1626227245334428613635938611360478169 : Int) * 2584808006475436430698460839441 + (64891003770319278240000000000 : Int) * 1009690627529467355741586265406640625) * (1009690627529467355741586265406640625 : Int) = (1651575293682209581698438611360478169 : Int) * 1009690627529467355741586265406640625 * 2584808006475436430698460839441 := rfl
  have hBridge21 : ((q11EdgeS002G010082P07U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = N3.frac (1651575293682209581698438611360478169) (1009690627529467355741586265406640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G010082P07LogArgument = N3.frac (1651575293682209581698438611360478169) (1009690627529467355741586265406640625) := rfl
  have hInt23 : (1009690627529467355741586265406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1009690627529467355741586265406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1651575293682209581698438611360478169 : Int) * 1009690627529467355741586265406640625 = (1651575293682209581698438611360478169 : Int) * 1009690627529467355741586265406640625 := rfl
  have hBridge26 : ((q11EdgeS002G010082P07U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = q11EdgeS002G010082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G010082P07AtanArgument_exact : q11EdgeS002G010082P07U / q11EdgeS002G010082Y = q11EdgeS002G010082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G010082P07U = N3.frac (1275236152771096987) (1004833631766705625) := rfl
  have hBridge2 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt3 : (1004833631766705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (159210704250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (254737126800000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1275236152771096987 : Int) * 1607733810826729 * (159210704250000000 : Int) = (1275236152771096987 : Int) * 1004833631766705625 * (254737126800000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G010082P07U / q11EdgeS002G010082Y) = N3.frac (1275236152771096987) (159210704250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G010082P07AtanArgument = N3.frac (1275236152771096987) (159210704250000000) := rfl
  have hInt10 : (159210704250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (159210704250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1275236152771096987 : Int) * 159210704250000000 = (1275236152771096987 : Int) * 159210704250000000 := rfl
  have hBridge13 : (q11EdgeS002G010082P07U / q11EdgeS002G010082Y) = q11EdgeS002G010082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G010082P07LogK : Int := 1
def q11EdgeS002G010082P07LogDown : Rat := ((449624417133 : Rat) / 549755813888)
def q11EdgeS002G010082P07LogUp : Rat := ((899248834267 : Rat) / 1099511627776)
def q11EdgeS002G010082P07LogY : Rat := ((-100131396755 : Rat) / 999380231021)
theorem q11EdgeS002G010082P07LogK_exact : logRed q11EdgeS002G010082P07LogArgument = q11EdgeS002G010082P07LogK := by
  have hBridge1 : q11EdgeS002G010082P07LogArgument = N3.frac (1651575293682209581698438611360478169) (1009690627529467355741586265406640625) := rfl
  have hInt2 : (1009690627529467355741586265406640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-302484330799513540614619412053653196 : Int) * 1651575293682209581698438611360478169 + (494780909967289286138266981244180669 : Int) * 1009690627529467355741586265406640625 = 1 := rfl
  have hBridge4 : q11EdgeS002G010082P07LogArgument.num = (1651575293682209581698438611360478169 : Int) ∧ q11EdgeS002G010082P07LogArgument.den = (1009690627529467355741586265406640625 : Nat) := N3.canonical hInt2 (-302484330799513540614619412053653196) (494780909967289286138266981244180669) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 120 ≤ 1651575293682209581698438611360478169 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1651575293682209581698438611360478169 : Nat) < 2 ^ (120 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1651575293682209581698438611360478169 = 120 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 119 ≤ 1009690627529467355741586265406640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1009690627529467355741586265406640625 : Nat) < 2 ^ (119 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1009690627529467355741586265406640625 = 119 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1009690627529467355741586265406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2019381255058934711483172530813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1651575293682209581698438611360478169 : Int) * 1 * (2019381255058934711483172530813281250 : Int) = (1651575293682209581698438611360478169 : Int) * 1009690627529467355741586265406640625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G010082P07LogArgument / pow2z (1 : Int)) = N3.frac (1651575293682209581698438611360478169) (2019381255058934711483172530813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2019381255058934711483172530813281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2019381255058934711483172530813281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1651575293682209581698438611360478169 : Int) * 3 ≤ (4 : Int) * 2019381255058934711483172530813281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3122799139189110100837374289171690493 rfl
  have hBridge42 : (q11EdgeS002G010082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2019381255058934711483172530813281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2019381255058934711483172530813281249 rfl
  have hInt45 : (2 : Int) * 2019381255058934711483172530813281250 ≤ (1651575293682209581698438611360478169 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 915963370928759322128970772454872007 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G010082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (120 : Int) - 119 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G010082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G010082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1651575293682209581698438611360478169 : Int) - (Nat.log2 1009690627529467355741586265406640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G010082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G010082P07LogDown_exact : rdn (q11EdgeS002G010082P07LogArgument / pow2z q11EdgeS002G010082P07LogK) = q11EdgeS002G010082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G010082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G010082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P07LogArgument = N3.frac (1651575293682209581698438611360478169) (1009690627529467355741586265406640625) := rfl
  have hInt10 : (1009690627529467355741586265406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2019381255058934711483172530813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1651575293682209581698438611360478169 : Int) * 1 * (2019381255058934711483172530813281250 : Int) = (1651575293682209581698438611360478169 : Int) * 1009690627529467355741586265406640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P07LogArgument / pow2z q11EdgeS002G010082P07LogK) = N3.frac (1651575293682209581698438611360478169) (2019381255058934711483172530813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2019381255058934711483172530813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (899248834266 : Int) * 2019381255058934711483172530813281250 ≤ (1651575293682209581698438611360478169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792451596588354125372268538006709644 rfl
  have hInt18 : (1651575293682209581698438611360478169 : Int) * 1099511627776 < ((899248834266 : Int)+1) * 2019381255058934711483172530813281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1226929658470580586110903992806571605 rfl
  have hBridge19 : (rdn (q11EdgeS002G010082P07LogArgument / pow2z q11EdgeS002G010082P07LogK)) = N3.frac (899248834266) 1099511627776 := root129_rdn_cert (899248834266 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082P07LogDown = N3.frac (449624417133) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899248834266 : Int) * 549755813888 = (449624417133 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G010082P07LogArgument / pow2z q11EdgeS002G010082P07LogK)) = q11EdgeS002G010082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082P07LogUp_exact : rup (q11EdgeS002G010082P07LogArgument / pow2z q11EdgeS002G010082P07LogK) = q11EdgeS002G010082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G010082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G010082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P07LogArgument = N3.frac (1651575293682209581698438611360478169) (1009690627529467355741586265406640625) := rfl
  have hInt10 : (1009690627529467355741586265406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2019381255058934711483172530813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1651575293682209581698438611360478169 : Int) * 1 * (2019381255058934711483172530813281250 : Int) = (1651575293682209581698438611360478169 : Int) * 1009690627529467355741586265406640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P07LogArgument / pow2z q11EdgeS002G010082P07LogK) = N3.frac (1651575293682209581698438611360478169) (2019381255058934711483172530813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2019381255058934711483172530813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((899248834267 : Int)-1) * 2019381255058934711483172530813281250 < (1651575293682209581698438611360478169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 792451596588354125372268538006709643 rfl
  have hInt18 : (1651575293682209581698438611360478169 : Int) * 1099511627776 ≤ (899248834267 : Int) * 2019381255058934711483172530813281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1226929658470580586110903992806571606 rfl
  have hBridge19 : (rup (q11EdgeS002G010082P07LogArgument / pow2z q11EdgeS002G010082P07LogK)) = N3.frac (899248834267) 1099511627776 := root129_rup_cert (899248834267 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082P07LogUp = N3.frac (899248834267) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899248834267 : Int) * 1099511627776 = (899248834267 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G010082P07LogArgument / pow2z q11EdgeS002G010082P07LogK)) = q11EdgeS002G010082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082P07LogY_exact : logCoordinate q11EdgeS002G010082P07LogDown = q11EdgeS002G010082P07LogY := by
  have hBridge1 : q11EdgeS002G010082P07LogDown = N3.frac (449624417133) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((449624417133 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-100131396755 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G010082P07LogDown - (1 : Rat)) = N3.frac (-100131396755) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((449624417133 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (999380231021 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G010082P07LogDown + (1 : Rat)) = N3.frac (999380231021) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100131396755 : Int) * 549755813888 * (999380231021 : Int) = (-100131396755 : Int) * 549755813888 * (999380231021 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G010082P07LogDown - (1 : Rat)) / (q11EdgeS002G010082P07LogDown + (1 : Rat))) = N3.frac (-100131396755) (999380231021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G010082P07LogDown = ((q11EdgeS002G010082P07LogDown - (1 : Rat)) / (q11EdgeS002G010082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G010082P07LogDown = N3.frac (-100131396755) (999380231021) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G010082P07LogY = N3.frac (-100131396755) (999380231021) := rfl
  have hInt23 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100131396755 : Int) * 999380231021 = (-100131396755 : Int) * 999380231021 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G010082P07LogDown = q11EdgeS002G010082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G010082P07LogH0 : Rat := ((691035557308488756453076050371536334026176897849554607273020936205134054836127016290395353702628871913286714659824536479068 : Rat) / 688716959781997121433007849489541880381253387438875020975909355130715136478439468922249295545339705584507919357741565123293)
def q11EdgeS002G010082P07LogH1 : Rat := ((231251639091428129732992489674591210645797006703486392879147988235965550455695967133589510856037031 : Rat) / 689571444888928436221571777772242044224468725833628181163074033808786833200937982727730968156761173)
def q11EdgeS002G010082P07LogH2 : Rat := ((695416686994081368289367577182120123657829559131609024956901904110458309728 : Rat) / 3452134950740283343964382393297549208324175054386388081543141920197566099265)
def q11EdgeS002G010082P07LogH3 : Rat := ((99532200912723087728067977935976860856863409437919 : Rat) / 691283596874703375383178662241420938708068967427333)
def q11EdgeS002G010082P07LogH4 : Rat := ((11076605977256425658497076 : Rat) / 98877323769403145739541659)
def q11EdgeS002G010082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082P07LogP1 : Rat := ((10026296616107224530025 : Rat) / 998760846155587330702441)
def q11EdgeS002G010082P07LogP2 : Rat := ((100526623834163181341095192890639082126500625 : Rat) / 997523227813424784102710912325282739838483358481)
def q11EdgeS002G010082P07LogP3 : Rat := ((1007909748377154170267635184871739668478764797162296407113493765625 : Rat) / 996287143070788843856964615670288371810728731424643024976375734544752121)
def q11EdgeS002G010082P07LogP4 : Rat := ((10105602099495344998142034830755973843267627629505043731499222556125525060854908125390625 : Rat) / 995052590027313760781488856814202084017992389370314835733151563937643337952291461367577154627361)
def q11EdgeS002G010082P07LogP5 : Rat := ((101321764133896241298362051768063767449463718994860086102933050858589298416106198014151454164084563535166015625 : Rat) / 993819566784988631216461543274952208342356980431277086545323744777366719305107458762264495736420931579376507009728088201)
def q11EdgeS002G010082P07LogP6 : Rat := ((1015882060873698233565447811630285435253894394541940242894818813621047807395571393303074108969397146082386316018556053585742431640625 : Rat) / 992588071448154479010067815611094980879732448302739500490800990754623419610909346527008781184775988722176147443696084991512068275618501333998641)
theorem q11EdgeS002G010082P07LogH6_exact : hsum (q11EdgeS002G010082P07LogY ^ 2) 6 0 = q11EdgeS002G010082P07LogH6 := by
  have hBridge1 : q11EdgeS002G010082P07LogY = N3.frac (-100131396755) (999380231021) := rfl
  have hInt2 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100131396755 : Int) * (-100131396755 : Int) * (998760846155587330702441 : Int) = (10026296616107224530025 : Int) * 999380231021 * 999380231021 := rfl
  have hBridge6 : (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) = N3.frac (10026296616107224530025) (998760846155587330702441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P07LogY ^ 2) = (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) := pow_two q11EdgeS002G010082P07LogY
  have hBridge8 : (q11EdgeS002G010082P07LogY ^ 2) = N3.frac (10026296616107224530025) (998760846155587330702441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G010082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G010082P07LogH5_exact : hsum (q11EdgeS002G010082P07LogY ^ 2) 5 1 = q11EdgeS002G010082P07LogH5 := by
  have hBridge1 : q11EdgeS002G010082P07LogY = N3.frac (-100131396755) (999380231021) := rfl
  have hInt2 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100131396755 : Int) * (-100131396755 : Int) * (998760846155587330702441 : Int) = (10026296616107224530025 : Int) * 999380231021 * 999380231021 := rfl
  have hBridge6 : (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) = N3.frac (10026296616107224530025) (998760846155587330702441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P07LogY ^ 2) = (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) := pow_two q11EdgeS002G010082P07LogY
  have hBridge8 : (q11EdgeS002G010082P07LogY ^ 2) = N3.frac (10026296616107224530025) (998760846155587330702441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10026296616107224530025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 998760846155587330702441 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G010082P07LogY ^ 2) * q11EdgeS002G010082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082P07LogY ^ 2) * q11EdgeS002G010082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082P07LogY ^ 2) * q11EdgeS002G010082P07LogH6)) = q11EdgeS002G010082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P07LogY ^ 2) 5 0 q11EdgeS002G010082P07LogH6 q11EdgeS002G010082P07LogH5 q11EdgeS002G010082P07LogH6_exact hBridge32
theorem q11EdgeS002G010082P07LogH4_exact : hsum (q11EdgeS002G010082P07LogY ^ 2) 4 2 = q11EdgeS002G010082P07LogH4 := by
  have hBridge1 : q11EdgeS002G010082P07LogY = N3.frac (-100131396755) (999380231021) := rfl
  have hInt2 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100131396755 : Int) * (-100131396755 : Int) * (998760846155587330702441 : Int) = (10026296616107224530025 : Int) * 999380231021 * 999380231021 := rfl
  have hBridge6 : (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) = N3.frac (10026296616107224530025) (998760846155587330702441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P07LogY ^ 2) = (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) := pow_two q11EdgeS002G010082P07LogY
  have hBridge8 : (q11EdgeS002G010082P07LogY ^ 2) = N3.frac (10026296616107224530025) (998760846155587330702441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P07LogH4 = N3.frac (11076605977256425658497076) (98877323769403145739541659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10986369307711460637726851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10026296616107224530025 : Int) * (1 : Int) * (10986369307711460637726851 : Int) = (10026296616107224530025 : Int) * 998760846155587330702441 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G010082P07LogY ^ 2) * q11EdgeS002G010082P07LogH5) = N3.frac (10026296616107224530025) (10986369307711460637726851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10986369307711460637726851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98877323769403145739541659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10986369307711460637726851 + (10026296616107224530025 : Int) * 9) * (98877323769403145739541659 : Int) = (11076605977256425658497076 : Int) * 9 * 10986369307711460637726851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082P07LogY ^ 2) * q11EdgeS002G010082P07LogH5)) = N3.frac (11076605977256425658497076) (98877323769403145739541659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98877323769403145739541659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98877323769403145739541659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11076605977256425658497076 : Int) * 98877323769403145739541659 = (11076605977256425658497076 : Int) * 98877323769403145739541659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082P07LogY ^ 2) * q11EdgeS002G010082P07LogH5)) = q11EdgeS002G010082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P07LogY ^ 2) 4 1 q11EdgeS002G010082P07LogH5 q11EdgeS002G010082P07LogH4 q11EdgeS002G010082P07LogH5_exact hBridge32
theorem q11EdgeS002G010082P07LogH3_exact : hsum (q11EdgeS002G010082P07LogY ^ 2) 3 3 = q11EdgeS002G010082P07LogH3 := by
  have hBridge1 : q11EdgeS002G010082P07LogY = N3.frac (-100131396755) (999380231021) := rfl
  have hInt2 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100131396755 : Int) * (-100131396755 : Int) * (998760846155587330702441 : Int) = (10026296616107224530025 : Int) * 999380231021 * 999380231021 := rfl
  have hBridge6 : (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) = N3.frac (10026296616107224530025) (998760846155587330702441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P07LogY ^ 2) = (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) := pow_two q11EdgeS002G010082P07LogY
  have hBridge8 : (q11EdgeS002G010082P07LogY ^ 2) = N3.frac (10026296616107224530025) (998760846155587330702441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P07LogH3 = N3.frac (99532200912723087728067977935976860856863409437919) (691283596874703375383178662241420938708068967427333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P07LogH4 = N3.frac (11076605977256425658497076) (98877323769403145739541659) := rfl
  have hInt19 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98877323769403145739541659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98754799553529053626168380320202991244009852489619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10026296616107224530025 : Int) * (11076605977256425658497076 : Int) * (98754799553529053626168380320202991244009852489619 : Int) = (111057337027719157414228230824838516121936706900 : Int) * 998760846155587330702441 * 98877323769403145739541659 := rfl
  have hBridge23 : ((q11EdgeS002G010082P07LogY ^ 2) * q11EdgeS002G010082P07LogH4) = N3.frac (111057337027719157414228230824838516121936706900) (98754799553529053626168380320202991244009852489619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98754799553529053626168380320202991244009852489619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (691283596874703375383178662241420938708068967427333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 98754799553529053626168380320202991244009852489619 + (111057337027719157414228230824838516121936706900 : Int) * 7) * (691283596874703375383178662241420938708068967427333 : Int) = (99532200912723087728067977935976860856863409437919 : Int) * 7 * 98754799553529053626168380320202991244009852489619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082P07LogY ^ 2) * q11EdgeS002G010082P07LogH4)) = N3.frac (99532200912723087728067977935976860856863409437919) (691283596874703375383178662241420938708068967427333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (691283596874703375383178662241420938708068967427333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (691283596874703375383178662241420938708068967427333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99532200912723087728067977935976860856863409437919 : Int) * 691283596874703375383178662241420938708068967427333 = (99532200912723087728067977935976860856863409437919 : Int) * 691283596874703375383178662241420938708068967427333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082P07LogY ^ 2) * q11EdgeS002G010082P07LogH4)) = q11EdgeS002G010082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P07LogY ^ 2) 3 2 q11EdgeS002G010082P07LogH4 q11EdgeS002G010082P07LogH3 q11EdgeS002G010082P07LogH4_exact hBridge32
theorem q11EdgeS002G010082P07LogH2_exact : hsum (q11EdgeS002G010082P07LogY ^ 2) 2 4 = q11EdgeS002G010082P07LogH2 := by
  have hBridge1 : q11EdgeS002G010082P07LogY = N3.frac (-100131396755) (999380231021) := rfl
  have hInt2 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100131396755 : Int) * (-100131396755 : Int) * (998760846155587330702441 : Int) = (10026296616107224530025 : Int) * 999380231021 * 999380231021 := rfl
  have hBridge6 : (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) = N3.frac (10026296616107224530025) (998760846155587330702441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P07LogY ^ 2) = (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) := pow_two q11EdgeS002G010082P07LogY
  have hBridge8 : (q11EdgeS002G010082P07LogY ^ 2) = N3.frac (10026296616107224530025) (998760846155587330702441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P07LogH2 = N3.frac (695416686994081368289367577182120123657829559131609024956901904110458309728) (3452134950740283343964382393297549208324175054386388081543141920197566099265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P07LogH3 = N3.frac (99532200912723087728067977935976860856863409437919) (691283596874703375383178662241420938708068967427333) := rfl
  have hInt19 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (691283596874703375383178662241420938708068967427333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (690426990148056668792876478659509841664835010877277616308628384039513219853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10026296616107224530025 : Int) * (99532200912723087728067977935976860856863409437919 : Int) * (690426990148056668792876478659509841664835010877277616308628384039513219853 : Int) = (997939369204939899298219704522056398598909650866281729654704014189017975 : Int) * 998760846155587330702441 * 691283596874703375383178662241420938708068967427333 := rfl
  have hBridge23 : ((q11EdgeS002G010082P07LogY ^ 2) * q11EdgeS002G010082P07LogH3) = N3.frac (997939369204939899298219704522056398598909650866281729654704014189017975) (690426990148056668792876478659509841664835010877277616308628384039513219853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (690426990148056668792876478659509841664835010877277616308628384039513219853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3452134950740283343964382393297549208324175054386388081543141920197566099265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 690426990148056668792876478659509841664835010877277616308628384039513219853 + (997939369204939899298219704522056398598909650866281729654704014189017975 : Int) * 5) * (3452134950740283343964382393297549208324175054386388081543141920197566099265 : Int) = (695416686994081368289367577182120123657829559131609024956901904110458309728 : Int) * 5 * 690426990148056668792876478659509841664835010877277616308628384039513219853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082P07LogY ^ 2) * q11EdgeS002G010082P07LogH3)) = N3.frac (695416686994081368289367577182120123657829559131609024956901904110458309728) (3452134950740283343964382393297549208324175054386388081543141920197566099265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3452134950740283343964382393297549208324175054386388081543141920197566099265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3452134950740283343964382393297549208324175054386388081543141920197566099265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (695416686994081368289367577182120123657829559131609024956901904110458309728 : Int) * 3452134950740283343964382393297549208324175054386388081543141920197566099265 = (695416686994081368289367577182120123657829559131609024956901904110458309728 : Int) * 3452134950740283343964382393297549208324175054386388081543141920197566099265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082P07LogY ^ 2) * q11EdgeS002G010082P07LogH3)) = q11EdgeS002G010082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P07LogY ^ 2) 2 3 q11EdgeS002G010082P07LogH3 q11EdgeS002G010082P07LogH2 q11EdgeS002G010082P07LogH3_exact hBridge32
theorem q11EdgeS002G010082P07LogH1_exact : hsum (q11EdgeS002G010082P07LogY ^ 2) 1 5 = q11EdgeS002G010082P07LogH1 := by
  have hBridge1 : q11EdgeS002G010082P07LogY = N3.frac (-100131396755) (999380231021) := rfl
  have hInt2 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100131396755 : Int) * (-100131396755 : Int) * (998760846155587330702441 : Int) = (10026296616107224530025 : Int) * 999380231021 * 999380231021 := rfl
  have hBridge6 : (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) = N3.frac (10026296616107224530025) (998760846155587330702441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P07LogY ^ 2) = (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) := pow_two q11EdgeS002G010082P07LogY
  have hBridge8 : (q11EdgeS002G010082P07LogY ^ 2) = N3.frac (10026296616107224530025) (998760846155587330702441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P07LogH1 = N3.frac (231251639091428129732992489674591210645797006703486392879147988235965550455695967133589510856037031) (689571444888928436221571777772242044224468725833628181163074033808786833200937982727730968156761173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P07LogH2 = N3.frac (695416686994081368289367577182120123657829559131609024956901904110458309728) (3452134950740283343964382393297549208324175054386388081543141920197566099265) := rfl
  have hInt19 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3452134950740283343964382393297549208324175054386388081543141920197566099265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (689571444888928436221571777772242044224468725833628181163074033808786833200937982727730968156761173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10026296616107224530025 : Int) * (695416686994081368289367577182120123657829559131609024956901904110458309728 : Int) * (689571444888928436221571777772242044224468725833628181163074033808786833200937982727730968156761173 : Int) = (1394490795118650992468563750510529237640764758943665824789976966369939388716639557679188137116640 : Int) * 998760846155587330702441 * 3452134950740283343964382393297549208324175054386388081543141920197566099265 := rfl
  have hBridge23 : ((q11EdgeS002G010082P07LogY ^ 2) * q11EdgeS002G010082P07LogH2) = N3.frac (1394490795118650992468563750510529237640764758943665824789976966369939388716639557679188137116640) (689571444888928436221571777772242044224468725833628181163074033808786833200937982727730968156761173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (689571444888928436221571777772242044224468725833628181163074033808786833200937982727730968156761173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (689571444888928436221571777772242044224468725833628181163074033808786833200937982727730968156761173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 689571444888928436221571777772242044224468725833628181163074033808786833200937982727730968156761173 + (1394490795118650992468563750510529237640764758943665824789976966369939388716639557679188137116640 : Int) * 3) * (689571444888928436221571777772242044224468725833628181163074033808786833200937982727730968156761173 : Int) = (231251639091428129732992489674591210645797006703486392879147988235965550455695967133589510856037031 : Int) * 3 * 689571444888928436221571777772242044224468725833628181163074033808786833200937982727730968156761173 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082P07LogY ^ 2) * q11EdgeS002G010082P07LogH2)) = N3.frac (231251639091428129732992489674591210645797006703486392879147988235965550455695967133589510856037031) (689571444888928436221571777772242044224468725833628181163074033808786833200937982727730968156761173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (689571444888928436221571777772242044224468725833628181163074033808786833200937982727730968156761173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (689571444888928436221571777772242044224468725833628181163074033808786833200937982727730968156761173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231251639091428129732992489674591210645797006703486392879147988235965550455695967133589510856037031 : Int) * 689571444888928436221571777772242044224468725833628181163074033808786833200937982727730968156761173 = (231251639091428129732992489674591210645797006703486392879147988235965550455695967133589510856037031 : Int) * 689571444888928436221571777772242044224468725833628181163074033808786833200937982727730968156761173 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082P07LogY ^ 2) * q11EdgeS002G010082P07LogH2)) = q11EdgeS002G010082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P07LogY ^ 2) 1 4 q11EdgeS002G010082P07LogH2 q11EdgeS002G010082P07LogH1 q11EdgeS002G010082P07LogH2_exact hBridge32
theorem q11EdgeS002G010082P07LogH0_exact : hsum (q11EdgeS002G010082P07LogY ^ 2) 0 6 = q11EdgeS002G010082P07LogH0 := by
  have hBridge1 : q11EdgeS002G010082P07LogY = N3.frac (-100131396755) (999380231021) := rfl
  have hInt2 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100131396755 : Int) * (-100131396755 : Int) * (998760846155587330702441 : Int) = (10026296616107224530025 : Int) * 999380231021 * 999380231021 := rfl
  have hBridge6 : (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) = N3.frac (10026296616107224530025) (998760846155587330702441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P07LogY ^ 2) = (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) := pow_two q11EdgeS002G010082P07LogY
  have hBridge8 : (q11EdgeS002G010082P07LogY ^ 2) = N3.frac (10026296616107224530025) (998760846155587330702441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P07LogH0 = N3.frac (691035557308488756453076050371536334026176897849554607273020936205134054836127016290395353702628871913286714659824536479068) (688716959781997121433007849489541880381253387438875020975909355130715136478439468922249295545339705584507919357741565123293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P07LogH1 = N3.frac (231251639091428129732992489674591210645797006703486392879147988235965550455695967133589510856037031) (689571444888928436221571777772242044224468725833628181163074033808786833200937982727730968156761173) := rfl
  have hInt19 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (689571444888928436221571777772242044224468725833628181163074033808786833200937982727730968156761173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (688716959781997121433007849489541880381253387438875020975909355130715136478439468922249295545339705584507919357741565123293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10026296616107224530025 : Int) * (231251639091428129732992489674591210645797006703486392879147988235965550455695967133589510856037031 : Int) * (688716959781997121433007849489541880381253387438875020975909355130715136478439468922249295545339705584507919357741565123293 : Int) = (2318597526491635020068200881994453644923510410679586297111581074418918357687547368146058157289166328778795302082971355775 : Int) * 998760846155587330702441 * 689571444888928436221571777772242044224468725833628181163074033808786833200937982727730968156761173 := rfl
  have hBridge23 : ((q11EdgeS002G010082P07LogY ^ 2) * q11EdgeS002G010082P07LogH1) = N3.frac (2318597526491635020068200881994453644923510410679586297111581074418918357687547368146058157289166328778795302082971355775) (688716959781997121433007849489541880381253387438875020975909355130715136478439468922249295545339705584507919357741565123293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (688716959781997121433007849489541880381253387438875020975909355130715136478439468922249295545339705584507919357741565123293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (688716959781997121433007849489541880381253387438875020975909355130715136478439468922249295545339705584507919357741565123293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 688716959781997121433007849489541880381253387438875020975909355130715136478439468922249295545339705584507919357741565123293 + (2318597526491635020068200881994453644923510410679586297111581074418918357687547368146058157289166328778795302082971355775 : Int) * 1) * (688716959781997121433007849489541880381253387438875020975909355130715136478439468922249295545339705584507919357741565123293 : Int) = (691035557308488756453076050371536334026176897849554607273020936205134054836127016290395353702628871913286714659824536479068 : Int) * 1 * 688716959781997121433007849489541880381253387438875020975909355130715136478439468922249295545339705584507919357741565123293 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082P07LogY ^ 2) * q11EdgeS002G010082P07LogH1)) = N3.frac (691035557308488756453076050371536334026176897849554607273020936205134054836127016290395353702628871913286714659824536479068) (688716959781997121433007849489541880381253387438875020975909355130715136478439468922249295545339705584507919357741565123293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (688716959781997121433007849489541880381253387438875020975909355130715136478439468922249295545339705584507919357741565123293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (688716959781997121433007849489541880381253387438875020975909355130715136478439468922249295545339705584507919357741565123293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (691035557308488756453076050371536334026176897849554607273020936205134054836127016290395353702628871913286714659824536479068 : Int) * 688716959781997121433007849489541880381253387438875020975909355130715136478439468922249295545339705584507919357741565123293 = (691035557308488756453076050371536334026176897849554607273020936205134054836127016290395353702628871913286714659824536479068 : Int) * 688716959781997121433007849489541880381253387438875020975909355130715136478439468922249295545339705584507919357741565123293 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082P07LogY ^ 2) * q11EdgeS002G010082P07LogH1)) = q11EdgeS002G010082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P07LogY ^ 2) 0 5 q11EdgeS002G010082P07LogH1 q11EdgeS002G010082P07LogH0 q11EdgeS002G010082P07LogH1_exact hBridge32
theorem q11EdgeS002G010082P07LogP0_exact : (q11EdgeS002G010082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G010082P07LogP0 := by
  have hBridge1 : q11EdgeS002G010082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G010082P07LogP1_exact : (q11EdgeS002G010082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G010082P07LogP1 := by
  have hBridge1 : q11EdgeS002G010082P07LogP1 = N3.frac (10026296616107224530025) (998760846155587330702441) := rfl
  have hBridge2 : q11EdgeS002G010082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082P07LogY = N3.frac (-100131396755) (999380231021) := rfl
  have hInt4 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100131396755 : Int) * (-100131396755 : Int) * (998760846155587330702441 : Int) = (10026296616107224530025 : Int) * 999380231021 * 999380231021 := rfl
  have hBridge8 : (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) = N3.frac (10026296616107224530025) (998760846155587330702441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P07LogY ^ 2) = (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) := pow_two q11EdgeS002G010082P07LogY
  have hBridge10 : (q11EdgeS002G010082P07LogY ^ 2) = N3.frac (10026296616107224530025) (998760846155587330702441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10026296616107224530025 : Int) * (998760846155587330702441 : Int) = (10026296616107224530025 : Int) * 1 * 998760846155587330702441 := rfl
  have hBridge15 : (q11EdgeS002G010082P07LogP0 * (q11EdgeS002G010082P07LogY ^ 2)) = N3.frac (10026296616107224530025) (998760846155587330702441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10026296616107224530025 : Int) * 998760846155587330702441 = (10026296616107224530025 : Int) * 998760846155587330702441 := rfl
  have hBridge19 : (q11EdgeS002G010082P07LogP0 * (q11EdgeS002G010082P07LogY ^ 2)) = q11EdgeS002G010082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P07LogY ^ 2) 0 q11EdgeS002G010082P07LogP0 q11EdgeS002G010082P07LogP1 q11EdgeS002G010082P07LogP0_exact hBridge19
theorem q11EdgeS002G010082P07LogP2_exact : (q11EdgeS002G010082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G010082P07LogP2 := by
  have hBridge1 : q11EdgeS002G010082P07LogP2 = N3.frac (100526623834163181341095192890639082126500625) (997523227813424784102710912325282739838483358481) := rfl
  have hBridge2 : q11EdgeS002G010082P07LogP1 = N3.frac (10026296616107224530025) (998760846155587330702441) := rfl
  have hBridge3 : q11EdgeS002G010082P07LogY = N3.frac (-100131396755) (999380231021) := rfl
  have hInt4 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100131396755 : Int) * (-100131396755 : Int) * (998760846155587330702441 : Int) = (10026296616107224530025 : Int) * 999380231021 * 999380231021 := rfl
  have hBridge8 : (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) = N3.frac (10026296616107224530025) (998760846155587330702441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P07LogY ^ 2) = (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) := pow_two q11EdgeS002G010082P07LogY
  have hBridge10 : (q11EdgeS002G010082P07LogY ^ 2) = N3.frac (10026296616107224530025) (998760846155587330702441) := hBridge9.trans hBridge8
  have hInt11 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (997523227813424784102710912325282739838483358481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10026296616107224530025 : Int) * (10026296616107224530025 : Int) * (997523227813424784102710912325282739838483358481 : Int) = (100526623834163181341095192890639082126500625 : Int) * 998760846155587330702441 * 998760846155587330702441 := rfl
  have hBridge15 : (q11EdgeS002G010082P07LogP1 * (q11EdgeS002G010082P07LogY ^ 2)) = N3.frac (100526623834163181341095192890639082126500625) (997523227813424784102710912325282739838483358481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (997523227813424784102710912325282739838483358481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (997523227813424784102710912325282739838483358481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100526623834163181341095192890639082126500625 : Int) * 997523227813424784102710912325282739838483358481 = (100526623834163181341095192890639082126500625 : Int) * 997523227813424784102710912325282739838483358481 := rfl
  have hBridge19 : (q11EdgeS002G010082P07LogP1 * (q11EdgeS002G010082P07LogY ^ 2)) = q11EdgeS002G010082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P07LogY ^ 2) 1 q11EdgeS002G010082P07LogP1 q11EdgeS002G010082P07LogP2 q11EdgeS002G010082P07LogP1_exact hBridge19
theorem q11EdgeS002G010082P07LogP3_exact : (q11EdgeS002G010082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G010082P07LogP3 := by
  have hBridge1 : q11EdgeS002G010082P07LogP3 = N3.frac (1007909748377154170267635184871739668478764797162296407113493765625) (996287143070788843856964615670288371810728731424643024976375734544752121) := rfl
  have hBridge2 : q11EdgeS002G010082P07LogP2 = N3.frac (100526623834163181341095192890639082126500625) (997523227813424784102710912325282739838483358481) := rfl
  have hBridge3 : q11EdgeS002G010082P07LogY = N3.frac (-100131396755) (999380231021) := rfl
  have hInt4 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100131396755 : Int) * (-100131396755 : Int) * (998760846155587330702441 : Int) = (10026296616107224530025 : Int) * 999380231021 * 999380231021 := rfl
  have hBridge8 : (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) = N3.frac (10026296616107224530025) (998760846155587330702441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P07LogY ^ 2) = (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) := pow_two q11EdgeS002G010082P07LogY
  have hBridge10 : (q11EdgeS002G010082P07LogY ^ 2) = N3.frac (10026296616107224530025) (998760846155587330702441) := hBridge9.trans hBridge8
  have hInt11 : (997523227813424784102710912325282739838483358481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (996287143070788843856964615670288371810728731424643024976375734544752121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100526623834163181341095192890639082126500625 : Int) * (10026296616107224530025 : Int) * (996287143070788843856964615670288371810728731424643024976375734544752121 : Int) = (1007909748377154170267635184871739668478764797162296407113493765625 : Int) * 997523227813424784102710912325282739838483358481 * 998760846155587330702441 := rfl
  have hBridge15 : (q11EdgeS002G010082P07LogP2 * (q11EdgeS002G010082P07LogY ^ 2)) = N3.frac (1007909748377154170267635184871739668478764797162296407113493765625) (996287143070788843856964615670288371810728731424643024976375734544752121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (996287143070788843856964615670288371810728731424643024976375734544752121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (996287143070788843856964615670288371810728731424643024976375734544752121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1007909748377154170267635184871739668478764797162296407113493765625 : Int) * 996287143070788843856964615670288371810728731424643024976375734544752121 = (1007909748377154170267635184871739668478764797162296407113493765625 : Int) * 996287143070788843856964615670288371810728731424643024976375734544752121 := rfl
  have hBridge19 : (q11EdgeS002G010082P07LogP2 * (q11EdgeS002G010082P07LogY ^ 2)) = q11EdgeS002G010082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P07LogY ^ 2) 2 q11EdgeS002G010082P07LogP2 q11EdgeS002G010082P07LogP3 q11EdgeS002G010082P07LogP2_exact hBridge19
theorem q11EdgeS002G010082P07LogP4_exact : (q11EdgeS002G010082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G010082P07LogP4 := by
  have hBridge1 : q11EdgeS002G010082P07LogP4 = N3.frac (10105602099495344998142034830755973843267627629505043731499222556125525060854908125390625) (995052590027313760781488856814202084017992389370314835733151563937643337952291461367577154627361) := rfl
  have hBridge2 : q11EdgeS002G010082P07LogP3 = N3.frac (1007909748377154170267635184871739668478764797162296407113493765625) (996287143070788843856964615670288371810728731424643024976375734544752121) := rfl
  have hBridge3 : q11EdgeS002G010082P07LogY = N3.frac (-100131396755) (999380231021) := rfl
  have hInt4 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100131396755 : Int) * (-100131396755 : Int) * (998760846155587330702441 : Int) = (10026296616107224530025 : Int) * 999380231021 * 999380231021 := rfl
  have hBridge8 : (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) = N3.frac (10026296616107224530025) (998760846155587330702441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P07LogY ^ 2) = (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) := pow_two q11EdgeS002G010082P07LogY
  have hBridge10 : (q11EdgeS002G010082P07LogY ^ 2) = N3.frac (10026296616107224530025) (998760846155587330702441) := hBridge9.trans hBridge8
  have hInt11 : (996287143070788843856964615670288371810728731424643024976375734544752121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (995052590027313760781488856814202084017992389370314835733151563937643337952291461367577154627361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1007909748377154170267635184871739668478764797162296407113493765625 : Int) * (10026296616107224530025 : Int) * (995052590027313760781488856814202084017992389370314835733151563937643337952291461367577154627361 : Int) = (10105602099495344998142034830755973843267627629505043731499222556125525060854908125390625 : Int) * 996287143070788843856964615670288371810728731424643024976375734544752121 * 998760846155587330702441 := rfl
  have hBridge15 : (q11EdgeS002G010082P07LogP3 * (q11EdgeS002G010082P07LogY ^ 2)) = N3.frac (10105602099495344998142034830755973843267627629505043731499222556125525060854908125390625) (995052590027313760781488856814202084017992389370314835733151563937643337952291461367577154627361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (995052590027313760781488856814202084017992389370314835733151563937643337952291461367577154627361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (995052590027313760781488856814202084017992389370314835733151563937643337952291461367577154627361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10105602099495344998142034830755973843267627629505043731499222556125525060854908125390625 : Int) * 995052590027313760781488856814202084017992389370314835733151563937643337952291461367577154627361 = (10105602099495344998142034830755973843267627629505043731499222556125525060854908125390625 : Int) * 995052590027313760781488856814202084017992389370314835733151563937643337952291461367577154627361 := rfl
  have hBridge19 : (q11EdgeS002G010082P07LogP3 * (q11EdgeS002G010082P07LogY ^ 2)) = q11EdgeS002G010082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P07LogY ^ 2) 3 q11EdgeS002G010082P07LogP3 q11EdgeS002G010082P07LogP4 q11EdgeS002G010082P07LogP3_exact hBridge19
theorem q11EdgeS002G010082P07LogP5_exact : (q11EdgeS002G010082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G010082P07LogP5 := by
  have hBridge1 : q11EdgeS002G010082P07LogP5 = N3.frac (101321764133896241298362051768063767449463718994860086102933050858589298416106198014151454164084563535166015625) (993819566784988631216461543274952208342356980431277086545323744777366719305107458762264495736420931579376507009728088201) := rfl
  have hBridge2 : q11EdgeS002G010082P07LogP4 = N3.frac (10105602099495344998142034830755973843267627629505043731499222556125525060854908125390625) (995052590027313760781488856814202084017992389370314835733151563937643337952291461367577154627361) := rfl
  have hBridge3 : q11EdgeS002G010082P07LogY = N3.frac (-100131396755) (999380231021) := rfl
  have hInt4 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100131396755 : Int) * (-100131396755 : Int) * (998760846155587330702441 : Int) = (10026296616107224530025 : Int) * 999380231021 * 999380231021 := rfl
  have hBridge8 : (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) = N3.frac (10026296616107224530025) (998760846155587330702441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P07LogY ^ 2) = (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) := pow_two q11EdgeS002G010082P07LogY
  have hBridge10 : (q11EdgeS002G010082P07LogY ^ 2) = N3.frac (10026296616107224530025) (998760846155587330702441) := hBridge9.trans hBridge8
  have hInt11 : (995052590027313760781488856814202084017992389370314835733151563937643337952291461367577154627361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (993819566784988631216461543274952208342356980431277086545323744777366719305107458762264495736420931579376507009728088201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10105602099495344998142034830755973843267627629505043731499222556125525060854908125390625 : Int) * (10026296616107224530025 : Int) * (993819566784988631216461543274952208342356980431277086545323744777366719305107458762264495736420931579376507009728088201 : Int) = (101321764133896241298362051768063767449463718994860086102933050858589298416106198014151454164084563535166015625 : Int) * 995052590027313760781488856814202084017992389370314835733151563937643337952291461367577154627361 * 998760846155587330702441 := rfl
  have hBridge15 : (q11EdgeS002G010082P07LogP4 * (q11EdgeS002G010082P07LogY ^ 2)) = N3.frac (101321764133896241298362051768063767449463718994860086102933050858589298416106198014151454164084563535166015625) (993819566784988631216461543274952208342356980431277086545323744777366719305107458762264495736420931579376507009728088201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (993819566784988631216461543274952208342356980431277086545323744777366719305107458762264495736420931579376507009728088201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (993819566784988631216461543274952208342356980431277086545323744777366719305107458762264495736420931579376507009728088201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101321764133896241298362051768063767449463718994860086102933050858589298416106198014151454164084563535166015625 : Int) * 993819566784988631216461543274952208342356980431277086545323744777366719305107458762264495736420931579376507009728088201 = (101321764133896241298362051768063767449463718994860086102933050858589298416106198014151454164084563535166015625 : Int) * 993819566784988631216461543274952208342356980431277086545323744777366719305107458762264495736420931579376507009728088201 := rfl
  have hBridge19 : (q11EdgeS002G010082P07LogP4 * (q11EdgeS002G010082P07LogY ^ 2)) = q11EdgeS002G010082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P07LogY ^ 2) 4 q11EdgeS002G010082P07LogP4 q11EdgeS002G010082P07LogP5 q11EdgeS002G010082P07LogP4_exact hBridge19
theorem q11EdgeS002G010082P07LogP6_exact : (q11EdgeS002G010082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G010082P07LogP6 := by
  have hBridge1 : q11EdgeS002G010082P07LogP6 = N3.frac (1015882060873698233565447811630285435253894394541940242894818813621047807395571393303074108969397146082386316018556053585742431640625) (992588071448154479010067815611094980879732448302739500490800990754623419610909346527008781184775988722176147443696084991512068275618501333998641) := rfl
  have hBridge2 : q11EdgeS002G010082P07LogP5 = N3.frac (101321764133896241298362051768063767449463718994860086102933050858589298416106198014151454164084563535166015625) (993819566784988631216461543274952208342356980431277086545323744777366719305107458762264495736420931579376507009728088201) := rfl
  have hBridge3 : q11EdgeS002G010082P07LogY = N3.frac (-100131396755) (999380231021) := rfl
  have hInt4 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100131396755 : Int) * (-100131396755 : Int) * (998760846155587330702441 : Int) = (10026296616107224530025 : Int) * 999380231021 * 999380231021 := rfl
  have hBridge8 : (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) = N3.frac (10026296616107224530025) (998760846155587330702441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P07LogY ^ 2) = (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) := pow_two q11EdgeS002G010082P07LogY
  have hBridge10 : (q11EdgeS002G010082P07LogY ^ 2) = N3.frac (10026296616107224530025) (998760846155587330702441) := hBridge9.trans hBridge8
  have hInt11 : (993819566784988631216461543274952208342356980431277086545323744777366719305107458762264495736420931579376507009728088201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (992588071448154479010067815611094980879732448302739500490800990754623419610909346527008781184775988722176147443696084991512068275618501333998641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101321764133896241298362051768063767449463718994860086102933050858589298416106198014151454164084563535166015625 : Int) * (10026296616107224530025 : Int) * (992588071448154479010067815611094980879732448302739500490800990754623419610909346527008781184775988722176147443696084991512068275618501333998641 : Int) = (1015882060873698233565447811630285435253894394541940242894818813621047807395571393303074108969397146082386316018556053585742431640625 : Int) * 993819566784988631216461543274952208342356980431277086545323744777366719305107458762264495736420931579376507009728088201 * 998760846155587330702441 := rfl
  have hBridge15 : (q11EdgeS002G010082P07LogP5 * (q11EdgeS002G010082P07LogY ^ 2)) = N3.frac (1015882060873698233565447811630285435253894394541940242894818813621047807395571393303074108969397146082386316018556053585742431640625) (992588071448154479010067815611094980879732448302739500490800990754623419610909346527008781184775988722176147443696084991512068275618501333998641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (992588071448154479010067815611094980879732448302739500490800990754623419610909346527008781184775988722176147443696084991512068275618501333998641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (992588071448154479010067815611094980879732448302739500490800990754623419610909346527008781184775988722176147443696084991512068275618501333998641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1015882060873698233565447811630285435253894394541940242894818813621047807395571393303074108969397146082386316018556053585742431640625 : Int) * 992588071448154479010067815611094980879732448302739500490800990754623419610909346527008781184775988722176147443696084991512068275618501333998641 = (1015882060873698233565447811630285435253894394541940242894818813621047807395571393303074108969397146082386316018556053585742431640625 : Int) * 992588071448154479010067815611094980879732448302739500490800990754623419610909346527008781184775988722176147443696084991512068275618501333998641 := rfl
  have hBridge19 : (q11EdgeS002G010082P07LogP5 * (q11EdgeS002G010082P07LogY ^ 2)) = q11EdgeS002G010082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P07LogY ^ 2) 5 q11EdgeS002G010082P07LogP5 q11EdgeS002G010082P07LogP6 q11EdgeS002G010082P07LogP5_exact hBridge19
def q11EdgeS002G010082P07LogPositive : QI := ⟨((541053818547 : Rat) / 1099511627776), ((270526909275 : Rat) / 549755813888)⟩
theorem q11EdgeS002G010082P07LogPositive_exact : logPos q11EdgeS002G010082P07LogArgument q11EdgeS002G010082P07LogK = q11EdgeS002G010082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G010082P07LogArgument q11EdgeS002G010082P07LogK q11EdgeS002G010082P07LogDown q11EdgeS002G010082P07LogUp q11EdgeS002G010082P07LogY q11EdgeS002G010082P07LogH0 q11EdgeS002G010082P07LogP6 q11EdgeS002G010082P07LogPositive
    q11EdgeS002G010082P07LogDown_exact q11EdgeS002G010082P07LogUp_exact q11EdgeS002G010082P07LogY_exact q11EdgeS002G010082P07LogH0_exact q11EdgeS002G010082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P07LogDown = N3.frac (449624417133) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G010082P07LogUp = N3.frac (899248834267) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G010082P07LogY = N3.frac (-100131396755) (999380231021) := rfl
  have hBridge7 : q11EdgeS002G010082P07LogH0 = N3.frac (691035557308488756453076050371536334026176897849554607273020936205134054836127016290395353702628871913286714659824536479068) (688716959781997121433007849489541880381253387438875020975909355130715136478439468922249295545339705584507919357741565123293) := rfl
  have hBridge8 : q11EdgeS002G010082P07LogP6 = N3.frac (1015882060873698233565447811630285435253894394541940242894818813621047807395571393303074108969397146082386316018556053585742431640625) (992588071448154479010067815611094980879732448302739500490800990754623419610909346527008781184775988722176147443696084991512068275618501333998641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (449624417133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449624417132 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G010082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (999380231021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 999380231020 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100131396755 : Int) * 1 < (0 : Int) * 999380231021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100131396754 rfl
  have hBridge16 : q11EdgeS002G010082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G010082P07LogY) = N3.frac (100131396755) (999380231021) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100131396755) (999380231021))
  have hInt18 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (688716959781997121433007849489541880381253387438875020975909355130715136478439468922249295545339705584507919357741565123293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (688290114375013049014476375197764761338871757896201737979250512206089224746764380837082050869056101146969648286343803297730674688272153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100131396755 : Int) * (691035557308488756453076050371536334026176897849554607273020936205134054836127016290395353702628871913286714659824536479068 : Int) * (688290114375013049014476375197764761338871757896201737979250512206089224746764380837082050869056101146969648286343803297730674688272153 : Int) = (-69194355560668827601859524539940669821273325514388858680893067970577822112758160775747925457406489860067387981673365520869528660624340 : Int) * 999380231021 * 688716959781997121433007849489541880381253387438875020975909355130715136478439468922249295545339705584507919357741565123293 := rfl
  have hBridge22 : (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogH0) = N3.frac (-69194355560668827601859524539940669821273325514388858680893067970577822112758160775747925457406489860067387981673365520869528660624340) (688290114375013049014476375197764761338871757896201737979250512206089224746764380837082050869056101146969648286343803297730674688272153) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (688290114375013049014476375197764761338871757896201737979250512206089224746764380837082050869056101146969648286343803297730674688272153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (688290114375013049014476375197764761338871757896201737979250512206089224746764380837082050869056101146969648286343803297730674688272153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-69194355560668827601859524539940669821273325514388858680893067970577822112758160775747925457406489860067387981673365520869528660624340 : Int) * (688290114375013049014476375197764761338871757896201737979250512206089224746764380837082050869056101146969648286343803297730674688272153 : Int) = (-138388711121337655203719049079881339642546651028777717361786135941155644225516321551495850914812979720134775963346731041739057321248680 : Int) * 1 * 688290114375013049014476375197764761338871757896201737979250512206089224746764380837082050869056101146969648286343803297730674688272153 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogH0)) = N3.frac (-138388711121337655203719049079881339642546651028777717361786135941155644225516321551495850914812979720134775963346731041739057321248680) (688290114375013049014476375197764761338871757896201737979250512206089224746764380837082050869056101146969648286343803297730674688272153) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (992588071448154479010067815611094980879732448302739500490800990754623419610909346527008781184775988722176147443696084991512068275618501333998641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (991972896152545477257177468950292932282360592001461741347678837025691238214607604664050179756537065697302088818136752008930581617397142964833358524280042461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100131396755 : Int) * (1015882060873698233565447811630285435253894394541940242894818813621047807395571393303074108969397146082386316018556053585742431640625 : Int) * (991972896152545477257177468950292932282360592001461741347678837025691238214607604664050179756537065697302088818136752008930581617397142964833358524280042461 : Int) = (101721689693631339769284513085598614291305563778749524948802172360527536221148782412758263566382809787540118126436848143801015833845887451171875 : Int) * 999380231021 * 992588071448154479010067815611094980879732448302739500490800990754623419610909346527008781184775988722176147443696084991512068275618501333998641 := rfl
  have hBridge32 : ((-q11EdgeS002G010082P07LogY) * q11EdgeS002G010082P07LogP6) = N3.frac (101721689693631339769284513085598614291305563778749524948802172360527536221148782412758263566382809787540118126436848143801015833845887451171875) (991972896152545477257177468950292932282360592001461741347678837025691238214607604664050179756537065697302088818136752008930581617397142964833358524280042461) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (999380231021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100131396755 : Int) * (-100131396755 : Int) * (998760846155587330702441 : Int) = (10026296616107224530025 : Int) * 999380231021 * 999380231021 := rfl
  have hBridge37 : (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) = N3.frac (10026296616107224530025) (998760846155587330702441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G010082P07LogY ^ 2) = (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogY) := pow_two q11EdgeS002G010082P07LogY
  have hBridge39 : (q11EdgeS002G010082P07LogY ^ 2) = N3.frac (10026296616107224530025) (998760846155587330702441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 998760846155587330702441 - (10026296616107224530025 : Int) * 1) * (998760846155587330702441 : Int) = (988734549539480106172416 : Int) * 1 * 998760846155587330702441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G010082P07LogY ^ 2)) = N3.frac (988734549539480106172416) (998760846155587330702441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (991972896152545477257177468950292932282360592001461741347678837025691238214607604664050179756537065697302088818136752008930581617397142964833358524280042461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (998760846155587330702441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (982014741975549448581384682678372131883907455741118702994491472086534539198668808687711277268344535704458202546089245864620264929026882994770717264561831936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (988734549539480106172416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (101721689693631339769284513085598614291305563778749524948802172360527536221148782412758263566382809787540118126436848143801015833845887451171875 : Int) * 998760846155587330702441 * (982014741975549448581384682678372131883907455741118702994491472086534539198668808687711277268344535704458202546089245864620264929026882994770717264561831936 : Int) = (101721689693631339769284513085598614291305563778749524948802172360527536221148782412758263566382809787540118126436848143801015833845887451171875 : Int) * 991972896152545477257177468950292932282360592001461741347678837025691238214607604664050179756537065697302088818136752008930581617397142964833358524280042461 * (988734549539480106172416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G010082P07LogY) * q11EdgeS002G010082P07LogP6) / ((1 : Rat) - (q11EdgeS002G010082P07LogY ^ 2))) = N3.frac (101721689693631339769284513085598614291305563778749524948802172360527536221148782412758263566382809787540118126436848143801015833845887451171875) (982014741975549448581384682678372131883907455741118702994491472086534539198668808687711277268344535704458202546089245864620264929026882994770717264561831936) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (982014741975549448581384682678372131883907455741118702994491472086534539198668808687711277268344535704458202546089245864620264929026882994770717264561831936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (491007370987774724290692341339186065941953727870559351497245736043267269599334404343855638634172267852229101273044622932310132464513441497385358632280915968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (101721689693631339769284513085598614291305563778749524948802172360527536221148782412758263566382809787540118126436848143801015833845887451171875 : Int) * (491007370987774724290692341339186065941953727870559351497245736043267269599334404343855638634172267852229101273044622932310132464513441497385358632280915968 : Int) = (101721689693631339769284513085598614291305563778749524948802172360527536221148782412758263566382809787540118126436848143801015833845887451171875 : Int) * 1 * 982014741975549448581384682678372131883907455741118702994491472086534539198668808687711277268344535704458202546089245864620264929026882994770717264561831936 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G010082P07LogY) * q11EdgeS002G010082P07LogP6) / ((1 : Rat) - (q11EdgeS002G010082P07LogY ^ 2)))) = N3.frac (101721689693631339769284513085598614291305563778749524948802172360527536221148782412758263566382809787540118126436848143801015833845887451171875) (491007370987774724290692341339186065941953727870559351497245736043267269599334404343855638634172267852229101273044622932310132464513441497385358632280915968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G010082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G010082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G010082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G010082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((899248834267 : Int) * 549755813888 - (449624417133 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G010082P07LogUp - q11EdgeS002G010082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (899248834266 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (449624417133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (899248834266 : Int) = (1 : Int) * 1099511627776 * (449624417133 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G010082P07LogUp - q11EdgeS002G010082P07LogDown) / q11EdgeS002G010082P07LogDown) = N3.frac (1) (899248834266) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (688290114375013049014476375197764761338871757896201737979250512206089224746764380837082050869056101146969648286343803297730674688272153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (491007370987774724290692341339186065941953727870559351497245736043267269599334404343855638634172267852229101273044622932310132464513441497385358632280915968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (113422702698175961311149930849351981232591311138099210195863765025994739277446247403430652524493793873864922394073307897363640599302604985896017844056891588608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-138388711121337655203719049079881339642546651028777717361786135941155644225516321551495850914812979720134775963346731041739057321248680 : Int) * 491007370987774724290692341339186065941953727870559351497245736043267269599334404343855638634172267852229101273044622932310132464513441497385358632280915968 - (101721689693631339769284513085598614291305563778749524948802172360527536221148782412758263566382809787540118126436848143801015833845887451171875 : Int) * 688290114375013049014476375197764761338871757896201737979250512206089224746764380837082050869056101146969648286343803297730674688272153) * (113422702698175961311149930849351981232591311138099210195863765025994739277446247403430652524493793873864922394073307897363640599302604985896017844056891588608 : Int) = (-22804949992007668937547512543235987835260639173291093728518627865393736687754466795044977875361770013823803734437292538886785432897422831981804274311302771605 : Int) * 688290114375013049014476375197764761338871757896201737979250512206089224746764380837082050869056101146969648286343803297730674688272153 * 491007370987774724290692341339186065941953727870559351497245736043267269599334404343855638634172267852229101273044622932310132464513441497385358632280915968 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P07LogY) * q11EdgeS002G010082P07LogP6) / ((1 : Rat) - (q11EdgeS002G010082P07LogY ^ 2))))) = N3.frac (-22804949992007668937547512543235987835260639173291093728518627865393736687754466795044977875361770013823803734437292538886785432897422831981804274311302771605) (113422702698175961311149930849351981232591311138099210195863765025994739277446247403430652524493793873864922394073307897363640599302604985896017844056891588608) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G010082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (113422702698175961311149930849351981232591311138099210195863765025994739277446247403430652524493793873864922394073307897363640599302604985896017844056891588608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (54084159230316143661093678879428854576392798966455082986766703141209954870913623525348020803686997353489361950909284542733974742556860440204628870037504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-22804949992007668937547512543235987835260639173291093728518627865393736687754466795044977875361770013823803734437292538886785432897422831981804274311302771605 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 113422702698175961311149930849351981232591311138099210195863765025994739277446247403430652524493793873864922394073307897363640599302604985896017844056891588608) * (54084159230316143661093678879428854576392798966455082986766703141209954870913623525348020803686997353489361950909284542733974742556860440204628870037504000000000000000000000 : Int) = (26614034936295461724428035736117654716988325586228505677652487371885013875151560081076232557034727903593460324254504481818495884233799550336857190498392117158386583602109543 : Int) * 113422702698175961311149930849351981232591311138099210195863765025994739277446247403430652524493793873864922394073307897363640599302604985896017844056891588608 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P07LogY) * q11EdgeS002G010082P07LogP6) / ((1 : Rat) - (q11EdgeS002G010082P07LogY ^ 2))))) + ((q11EdgeS002G010082P07LogK : Rat) * L2.lo)) = N3.frac (26614034936295461724428035736117654716988325586228505677652487371885013875151560081076232557034727903593460324254504481818495884233799550336857190498392117158386583602109543) (54084159230316143661093678879428854576392798966455082986766703141209954870913623525348020803686997353489361950909284542733974742556860440204628870037504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (688290114375013049014476375197764761338871757896201737979250512206089224746764380837082050869056101146969648286343803297730674688272153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (491007370987774724290692341339186065941953727870559351497245736043267269599334404343855638634172267852229101273044622932310132464513441497385358632280915968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (113422702698175961311149930849351981232591311138099210195863765025994739277446247403430652524493793873864922394073307897363640599302604985896017844056891588608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-138388711121337655203719049079881339642546651028777717361786135941155644225516321551495850914812979720134775963346731041739057321248680 : Int) * 491007370987774724290692341339186065941953727870559351497245736043267269599334404343855638634172267852229101273044622932310132464513441497385358632280915968 + (101721689693631339769284513085598614291305563778749524948802172360527536221148782412758263566382809787540118126436848143801015833845887451171875 : Int) * 688290114375013049014476375197764761338871757896201737979250512206089224746764380837082050869056101146969648286343803297730674688272153) * (113422702698175961311149930849351981232591311138099210195863765025994739277446247403430652524493793873864922394073307897363640599302604985896017844056891588608 : Int) = (-22804949991960673516909054864262578390215092613488510558052845584867390084123903073310807137887075696056134876315449004312371609054986762666567474308861365355 : Int) * 688290114375013049014476375197764761338871757896201737979250512206089224746764380837082050869056101146969648286343803297730674688272153 * 491007370987774724290692341339186065941953727870559351497245736043267269599334404343855638634172267852229101273044622932310132464513441497385358632280915968 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P07LogY) * q11EdgeS002G010082P07LogP6) / ((1 : Rat) - (q11EdgeS002G010082P07LogY ^ 2))))) = N3.frac (-22804949991960673516909054864262578390215092613488510558052845584867390084123903073310807137887075696056134876315449004312371609054986762666567474308861365355) (113422702698175961311149930849351981232591311138099210195863765025994739277446247403430652524493793873864922394073307897363640599302604985896017844056891588608) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (113422702698175961311149930849351981232591311138099210195863765025994739277446247403430652524493793873864922394073307897363640599302604985896017844056891588608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (899248834266 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (113422702698175961311149930849351981232591311138099210195863765025994739277446247403430652524493793873864922394073307897363640599302604985896017844056891588608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-22804949991960673516909054864262578390215092613488510558052845584867390084123903073310807137887075696056134876315449004312371609054986762666567474308861365355 : Int) * 899248834266 + (1 : Int) * 113422702698175961311149930849351981232591311138099210195863765025994739277446247403430652524493793873864922394073307897363640599302604985896017844056891588608) * (113422702698175961311149930849351981232591311138099210195863765025994739277446247403430652524493793873864922394073307897363640599302604985896017844056891588608 : Int) = (-22804949991834543019569288228525387091568094205712438051441551025838515755525869919930739003593189551520616824781987554546207595035743660851009334921874345067 : Int) * 113422702698175961311149930849351981232591311138099210195863765025994739277446247403430652524493793873864922394073307897363640599302604985896017844056891588608 * 899248834266 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P07LogY) * q11EdgeS002G010082P07LogP6) / ((1 : Rat) - (q11EdgeS002G010082P07LogY ^ 2))))) + ((q11EdgeS002G010082P07LogUp - q11EdgeS002G010082P07LogDown) / q11EdgeS002G010082P07LogDown)) = N3.frac (-22804949991834543019569288228525387091568094205712438051441551025838515755525869919930739003593189551520616824781987554546207595035743660851009334921874345067) (113422702698175961311149930849351981232591311138099210195863765025994739277446247403430652524493793873864922394073307897363640599302604985896017844056891588608) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G010082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (113422702698175961311149930849351981232591311138099210195863765025994739277446247403430652524493793873864922394073307897363640599302604985896017844056891588608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (54084159230316143661093678879428854576392798966455082986766703141209954870913623525348020803686997353489361950909284542733974742556860440204628870037504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-22804949991834543019569288228525387091568094205712438051441551025838515755525869919930739003593189551520616824781987554546207595035743660851009334921874345067 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 113422702698175961311149930849351981232591311138099210195863765025994739277446247403430652524493793873864922394073307897363640599302604985896017844056891588608) * (54084159230316143661093678879428854576392798966455082986766703141209954870913623525348020803686997353489361950909284542733974742556860440204628870037504000000000000000000000 : Int) = (26614034936378014595222163685550398125670049609297891043286293672378883724558975776333530841110477639285779031806364708551914711412636601265048652056129005816860560616678297 : Int) * 113422702698175961311149930849351981232591311138099210195863765025994739277446247403430652524493793873864922394073307897363640599302604985896017844056891588608 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P07LogY) * q11EdgeS002G010082P07LogP6) / ((1 : Rat) - (q11EdgeS002G010082P07LogY ^ 2))))) + ((q11EdgeS002G010082P07LogUp - q11EdgeS002G010082P07LogDown) / q11EdgeS002G010082P07LogDown)) + ((q11EdgeS002G010082P07LogK : Rat) * L2.hi)) = N3.frac (26614034936378014595222163685550398125670049609297891043286293672378883724558975776333530841110477639285779031806364708551914711412636601265048652056129005816860560616678297) (54084159230316143661093678879428854576392798966455082986766703141209954870913623525348020803686997353489361950909284542733974742556860440204628870037504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (54084159230316143661093678879428854576392798966455082986766703141209954870913623525348020803686997353489361950909284542733974742556860440204628870037504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (541053818547 : Int) * 54084159230316143661093678879428854576392798966455082986766703141209954870913623525348020803686997353489361950909284542733974742556860440204628870037504000000000000000000000 ≤ (26614034936295461724428035736117654716988325586228505677652487371885013875151560081076232557034727903593460324254504481818495884233799550336857190498392117158386583602109543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27029610053209918789835157555678463908936116179845733130950022610878992456072489787134662363191102587465035862561968606420790703696886454187903146757844146234973131393466368 rfl
  have hInt115 : (26614034936295461724428035736117654716988325586228505677652487371885013875151560081076232557034727903593460324254504481818495884233799550336857190498392117158386583602109543 : Int) * 1099511627776 < ((541053818547 : Int)+1) * 54084159230316143661093678879428854576392798966455082986766703141209954870913623525348020803686997353489361950909284542733974742556860440204628870037504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27054549177106224871258521323750390667456682786609349855816680530330962414841133738213358440495894766024326088347315936313184038859973986016725723279659853765026868606533631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P07LogY) * q11EdgeS002G010082P07LogP6) / ((1 : Rat) - (q11EdgeS002G010082P07LogY ^ 2))))) + ((q11EdgeS002G010082P07LogK : Rat) * L2.lo))) = N3.frac (541053818547) 1099511627776 := root129_rdn_cert (541053818547 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (54084159230316143661093678879428854576392798966455082986766703141209954870913623525348020803686997353489361950909284542733974742556860440204628870037504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((541053818550 : Int)-1) * 54084159230316143661093678879428854576392798966455082986766703141209954870913623525348020803686997353489361950909284542733974742556860440204628870037504000000000000000000000 < (26614034936378014595222163685550398125670049609297891043286293672378883724558975776333530841110477639285779031806364708551914711412636601265048652056129005816860560616678297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9629132937011062930860520909797945663173797406794862548116047159894702812088042204537872334480216320608653793237165409920796943298371158910460462283231549659872708601577471 rfl
  have hInt119 : (26614034936378014595222163685550398125670049609297891043286293672378883724558975776333530841110477639285779031806364708551914711412636601265048652056129005816860560616678297 : Int) * 1099511627776 ≤ (541053818550 : Int) * 54084159230316143661093678879428854576392798966455082986766703141209954870913623525348020803686997353489361950909284542733974742556860440204628870037504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44455026293305080730233157969630908913219001559660220438650655981315252058825581320810148469206781032880708157672119132813177799258489281294168407754272450340127291398422528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P07LogY) * q11EdgeS002G010082P07LogP6) / ((1 : Rat) - (q11EdgeS002G010082P07LogY ^ 2))))) + ((q11EdgeS002G010082P07LogUp - q11EdgeS002G010082P07LogDown) / q11EdgeS002G010082P07LogDown)) + ((q11EdgeS002G010082P07LogK : Rat) * L2.hi))) = N3.frac (541053818550) 1099511627776 := root129_rup_cert (541053818550 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G010082P07LogPositive.lo = N3.frac (541053818547) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G010082P07LogPositive.hi = N3.frac (270526909275) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (541053818547 : Int) * 1099511627776 = (541053818547 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P07LogY) * q11EdgeS002G010082P07LogP6) / ((1 : Rat) - (q11EdgeS002G010082P07LogY ^ 2))))) + ((q11EdgeS002G010082P07LogK : Rat) * L2.lo))) = q11EdgeS002G010082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (541053818550 : Int) * 549755813888 = (270526909275 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G010082P07LogY * q11EdgeS002G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P07LogY) * q11EdgeS002G010082P07LogP6) / ((1 : Rat) - (q11EdgeS002G010082P07LogY ^ 2))))) + ((q11EdgeS002G010082P07LogUp - q11EdgeS002G010082P07LogDown) / q11EdgeS002G010082P07LogDown)) + ((q11EdgeS002G010082P07LogK : Rat) * L2.hi))) = q11EdgeS002G010082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G010082P07LogValue : QI := ⟨((541053818547 : Rat) / 1099511627776), ((270526909275 : Rat) / 549755813888)⟩
theorem q11EdgeS002G010082P07LogValue_exact : logI q11EdgeS002G010082P07LogArgument = q11EdgeS002G010082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G010082P07LogArgument q11EdgeS002G010082P07LogK q11EdgeS002G010082P07LogPositive q11EdgeS002G010082P07LogValue q11EdgeS002G010082P07LogK_exact q11EdgeS002G010082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P07LogArgument = N3.frac (1651575293682209581698438611360478169) (1009690627529467355741586265406640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1009690627529467355741586265406640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009690627529467355741586265406640624 rfl
  have hInt7 : (0 : Int) * 1009690627529467355741586265406640625 < (1651575293682209581698438611360478169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1651575293682209581698438611360478168 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G010082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082P07LogPositive.lo = N3.frac (541053818547) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G010082P07LogPositive.hi = N3.frac (270526909275) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G010082P07LogValue.lo = N3.frac (541053818547) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G010082P07LogValue.hi = N3.frac (270526909275) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (541053818547 : Int) * 1099511627776 = (541053818547 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G010082P07LogPositive.lo = q11EdgeS002G010082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (270526909275 : Int) * 549755813888 = (270526909275 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G010082P07LogPositive.hi = q11EdgeS002G010082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G010082P07AtanMagnitude : Rat := ((1275236152771096987 : Rat) / 159210704250000000)
def q11EdgeS002G010082P07AtanReduced : Rat := ((159210704250000000 : Rat) / 1275236152771096987)
def q11EdgeS002G010082P07AtanRatio : Rat := ((159210704250000000 : Rat) / 1275236152771096987)
def q11EdgeS002G010082P07AtanDown : Rat := ((34317961463 : Rat) / 274877906944)
def q11EdgeS002G010082P07AtanUp : Rat := ((137271845853 : Rat) / 1099511627776)
def q11EdgeS002G010082P07AtanIndex : Nat := 0
theorem q11EdgeS002G010082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G010082P07AtanArgument = q11EdgeS002G010082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G010082P07AtanArgument = N3.frac (1275236152771096987) (159210704250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (159210704250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159210704249999999 rfl
  have hInt5 : (0 : Int) * 159210704250000000 ≤ (1275236152771096987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1275236152771096987 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G010082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G010082P07AtanMagnitude = N3.frac (1275236152771096987) (159210704250000000) := rfl
  have hInt8 : (159210704250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (159210704250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1275236152771096987 : Int) * 159210704250000000 = (1275236152771096987 : Int) * 159210704250000000 := rfl
  have hBridge11 : q11EdgeS002G010082P07AtanArgument = q11EdgeS002G010082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G010082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G010082P07AtanMagnitude = q11EdgeS002G010082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G010082P07AtanMagnitude = N3.frac (1275236152771096987) (159210704250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (159210704250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159210704249999999 rfl
  have hInt5 : (1 : Int) * 159210704250000000 < (1275236152771096987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116025448521096986 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G010082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (159210704250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1275236152771096987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1275236152771096987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 159210704250000000 * (1275236152771096987 : Int) = (159210704250000000 : Int) * 1 * (1275236152771096987 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G010082P07AtanMagnitude) = N3.frac (159210704250000000) (1275236152771096987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G010082P07AtanReduced = N3.frac (159210704250000000) (1275236152771096987) := rfl
  have hInt14 : (1275236152771096987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1275236152771096987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (159210704250000000 : Int) * 1275236152771096987 = (159210704250000000 : Int) * 1275236152771096987 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G010082P07AtanMagnitude) = q11EdgeS002G010082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G010082P07AtanIndex_exact : atIdx q11EdgeS002G010082P07AtanReduced = q11EdgeS002G010082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G010082P07AtanReduced = N3.frac (159210704250000000) (1275236152771096987) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1275236152771096987 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1275236152771096986 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (159210704250000000 : Int) * 8 < (1 : Int) * 1275236152771096987 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1550518771096986 rfl
  have hBridge13 : q11EdgeS002G010082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G010082P07AtanIndex]
theorem q11EdgeS002G010082P07AtanRatio_exact : (q11EdgeS002G010082P07AtanReduced - (q11EdgeS002G010082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G010082P07AtanReduced * ((q11EdgeS002G010082P07AtanIndex : Rat) / 4)) = q11EdgeS002G010082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G010082P07AtanReduced = N3.frac (159210704250000000) (1275236152771096987) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G010082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G010082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G010082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G010082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1275236152771096987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1275236152771096987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((159210704250000000 : Int) * 1 - (0 : Int) * 1275236152771096987) * (1275236152771096987 : Int) = (159210704250000000 : Int) * 1275236152771096987 * 1 := rfl
  have hBridge16 : (q11EdgeS002G010082P07AtanReduced - ((q11EdgeS002G010082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (159210704250000000) (1275236152771096987) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1275236152771096987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (159210704250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1275236152771096987 * 1 := rfl
  have hBridge22 : (q11EdgeS002G010082P07AtanReduced * ((q11EdgeS002G010082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G010082P07AtanReduced * ((q11EdgeS002G010082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1275236152771096987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1275236152771096987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (159210704250000000 : Int) * 1 * (1275236152771096987 : Int) = (159210704250000000 : Int) * 1275236152771096987 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082P07AtanReduced - ((q11EdgeS002G010082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082P07AtanReduced * ((q11EdgeS002G010082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (159210704250000000) (1275236152771096987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G010082P07AtanRatio = N3.frac (159210704250000000) (1275236152771096987) := rfl
  have hInt35 : (1275236152771096987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1275236152771096987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (159210704250000000 : Int) * 1275236152771096987 = (159210704250000000 : Int) * 1275236152771096987 := rfl
  have hBridge38 : ((q11EdgeS002G010082P07AtanReduced - ((q11EdgeS002G010082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082P07AtanReduced * ((q11EdgeS002G010082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G010082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G010082P07AtanDown_exact : rdn q11EdgeS002G010082P07AtanRatio = q11EdgeS002G010082P07AtanDown := by
  have hBridge1 : q11EdgeS002G010082P07AtanRatio = N3.frac (159210704250000000) (1275236152771096987) := rfl
  have hInt2 : 0 < (1275236152771096987 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (137271845852 : Int) * 1275236152771096987 ≤ (159210704250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1189273007594352076 rfl
  have hInt4 : (159210704250000000 : Int) * 1099511627776 < ((137271845852 : Int)+1) * 1275236152771096987 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85963145176744910 rfl
  have hBridge5 : (rdn q11EdgeS002G010082P07AtanRatio) = N3.frac (137271845852) 1099511627776 := root129_rdn_cert (137271845852 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082P07AtanDown = N3.frac (34317961463) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137271845852 : Int) * 274877906944 = (34317961463 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G010082P07AtanRatio) = q11EdgeS002G010082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G010082P07AtanUp_exact : rup q11EdgeS002G010082P07AtanRatio = q11EdgeS002G010082P07AtanUp := by
  have hBridge1 : q11EdgeS002G010082P07AtanRatio = N3.frac (159210704250000000) (1275236152771096987) := rfl
  have hInt2 : 0 < (1275236152771096987 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((137271845853 : Int)-1) * 1275236152771096987 < (159210704250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1189273007594352075 rfl
  have hInt4 : (159210704250000000 : Int) * 1099511627776 ≤ (137271845853 : Int) * 1275236152771096987 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85963145176744911 rfl
  have hBridge5 : (rup q11EdgeS002G010082P07AtanRatio) = N3.frac (137271845853) 1099511627776 := root129_rup_cert (137271845853 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082P07AtanUp = N3.frac (137271845853) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137271845853 : Int) * 1099511627776 = (137271845853 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G010082P07AtanRatio) = q11EdgeS002G010082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G010082P07AtanH0 : Rat := ((8489072348086879216012791839302178508028690733831196230204280506530533817819494294173908534440310040481829926792610453 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G010082P07AtanH1 : Rat := ((37296238803213882875629882739895396086806682916439004549783612416531367056397429949421819856123 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G010082P07AtanH2 : Rat := ((295643537134633658525103127313595083227486935091135194202880989070811253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G010082P07AtanH3 : Rat := ((558425532234369032840694230781554992583536530079 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G010082P07AtanH4 : Rat := ((820536998674273979707175 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G010082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082P07AtanP1 : Rat := ((1177722478975953100369 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G010082P07AtanP2 : Rat := ((1387030237485264292509207242883863387936161 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G010082P07AtanP3 : Rat := ((1633536689705750411638154440130461566624507724783902520197543409 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G010082P07AtanP4 : Rat := ((1923852879698428662528847527143104645547344691948824858658735718289912634351011417921 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G010082P07AtanP5 : Rat := ((2265764782663459479735210287083752223783122316884254524810536839985677169322221503193227571768918718312849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G010082P07AtanP6 : Rat := ((2668442116614821102873639383930150269385439887984962001560920607306381461665505972159574739049603878663642184288004758439341281 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G010082P07AtanH6_exact : hsum (-q11EdgeS002G010082P07AtanDown ^ 2) 6 0 = q11EdgeS002G010082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G010082P07AtanDown = N3.frac (34317961463) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34317961463 : Int) * (34317961463 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1177722478975953100369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P07AtanDown ^ 2) = (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) := pow_two q11EdgeS002G010082P07AtanDown
  have hBridge8 : (q11EdgeS002G010082P07AtanDown ^ 2) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P07AtanDown ^ 2)) = N3.frac (-1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G010082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G010082P07AtanH5_exact : hsum (-q11EdgeS002G010082P07AtanDown ^ 2) 5 1 = q11EdgeS002G010082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G010082P07AtanDown = N3.frac (34317961463) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34317961463 : Int) * (34317961463 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1177722478975953100369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P07AtanDown ^ 2) = (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) := pow_two q11EdgeS002G010082P07AtanDown
  have hBridge8 : (q11EdgeS002G010082P07AtanDown ^ 2) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P07AtanDown ^ 2)) = N3.frac (-1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1177722478975953100369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P07AtanDown ^ 2)) * q11EdgeS002G010082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082P07AtanDown ^ 2)) * q11EdgeS002G010082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082P07AtanDown ^ 2)) * q11EdgeS002G010082P07AtanH6)) = q11EdgeS002G010082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P07AtanDown ^ 2) 5 0 q11EdgeS002G010082P07AtanH6 q11EdgeS002G010082P07AtanH5 q11EdgeS002G010082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9cfd4c5f43275813 : q11EdgeS002G010082P07AtanH4 = N3.frac (820536998674273979707175) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G010082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P07AtanH4_exact : hsum (-q11EdgeS002G010082P07AtanDown ^ 2) 4 2 = q11EdgeS002G010082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G010082P07AtanDown = N3.frac (34317961463) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34317961463 : Int) * (34317961463 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1177722478975953100369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P07AtanDown ^ 2) = (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) := pow_two q11EdgeS002G010082P07AtanDown
  have hBridge8 : (q11EdgeS002G010082P07AtanDown ^ 2) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P07AtanDown ^ 2)) = N3.frac (-1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P07AtanH4 = N3.frac (820536998674273979707175) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9cfd4c5f43275813
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1177722478975953100369 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1177722478975953100369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P07AtanDown ^ 2)) * q11EdgeS002G010082P07AtanH5) = N3.frac (-1177722478975953100369) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1177722478975953100369 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (820536998674273979707175 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082P07AtanDown ^ 2)) * q11EdgeS002G010082P07AtanH5)) = N3.frac (820536998674273979707175) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (820536998674273979707175 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (820536998674273979707175 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082P07AtanDown ^ 2)) * q11EdgeS002G010082P07AtanH5)) = q11EdgeS002G010082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P07AtanDown ^ 2) 4 1 q11EdgeS002G010082P07AtanH5 q11EdgeS002G010082P07AtanH4 q11EdgeS002G010082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_25af503bf14a4775 : q11EdgeS002G010082P07AtanH3 = N3.frac (558425532234369032840694230781554992583536530079) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G010082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P07AtanH3_exact : hsum (-q11EdgeS002G010082P07AtanDown ^ 2) 3 3 = q11EdgeS002G010082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G010082P07AtanDown = N3.frac (34317961463) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34317961463 : Int) * (34317961463 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1177722478975953100369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P07AtanDown ^ 2) = (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) := pow_two q11EdgeS002G010082P07AtanDown
  have hBridge8 : (q11EdgeS002G010082P07AtanDown ^ 2) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P07AtanDown ^ 2)) = N3.frac (-1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P07AtanH3 = N3.frac (558425532234369032840694230781554992583536530079) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_25af503bf14a4775
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P07AtanH4 = N3.frac (820536998674273979707175) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9cfd4c5f43275813
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1177722478975953100369 : Int) * (820536998674273979707175 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-966364868170154294055287588635011632004447575 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P07AtanDown ^ 2)) * q11EdgeS002G010082P07AtanH4) = N3.frac (-966364868170154294055287588635011632004447575) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-966364868170154294055287588635011632004447575 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (558425532234369032840694230781554992583536530079 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082P07AtanDown ^ 2)) * q11EdgeS002G010082P07AtanH4)) = N3.frac (558425532234369032840694230781554992583536530079) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (558425532234369032840694230781554992583536530079 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (558425532234369032840694230781554992583536530079 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082P07AtanDown ^ 2)) * q11EdgeS002G010082P07AtanH4)) = q11EdgeS002G010082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P07AtanDown ^ 2) 3 2 q11EdgeS002G010082P07AtanH4 q11EdgeS002G010082P07AtanH3 q11EdgeS002G010082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cfb499977e9e49a1 : q11EdgeS002G010082P07AtanH2 = N3.frac (295643537134633658525103127313595083227486935091135194202880989070811253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G010082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P07AtanH2_exact : hsum (-q11EdgeS002G010082P07AtanDown ^ 2) 2 4 = q11EdgeS002G010082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G010082P07AtanDown = N3.frac (34317961463) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34317961463 : Int) * (34317961463 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1177722478975953100369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P07AtanDown ^ 2) = (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) := pow_two q11EdgeS002G010082P07AtanDown
  have hBridge8 : (q11EdgeS002G010082P07AtanDown ^ 2) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P07AtanDown ^ 2)) = N3.frac (-1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P07AtanH2 = N3.frac (295643537134633658525103127313595083227486935091135194202880989070811253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cfb499977e9e49a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P07AtanH3 = N3.frac (558425532234369032840694230781554992583536530079) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_25af503bf14a4775
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1177722478975953100369 : Int) * (558425532234369032840694230781554992583536530079 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-657670302146527103632947194255716336360344453198934693519168274499151 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P07AtanDown ^ 2)) * q11EdgeS002G010082P07AtanH3) = N3.frac (-657670302146527103632947194255716336360344453198934693519168274499151) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-657670302146527103632947194255716336360344453198934693519168274499151 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (295643537134633658525103127313595083227486935091135194202880989070811253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082P07AtanDown ^ 2)) * q11EdgeS002G010082P07AtanH3)) = N3.frac (295643537134633658525103127313595083227486935091135194202880989070811253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (295643537134633658525103127313595083227486935091135194202880989070811253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (295643537134633658525103127313595083227486935091135194202880989070811253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082P07AtanDown ^ 2)) * q11EdgeS002G010082P07AtanH3)) = q11EdgeS002G010082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P07AtanDown ^ 2) 2 3 q11EdgeS002G010082P07AtanH3 q11EdgeS002G010082P07AtanH2 q11EdgeS002G010082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_689a849f1516d87f : q11EdgeS002G010082P07AtanH1 = N3.frac (37296238803213882875629882739895396086806682916439004549783612416531367056397429949421819856123) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G010082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P07AtanH1_exact : hsum (-q11EdgeS002G010082P07AtanDown ^ 2) 1 5 = q11EdgeS002G010082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G010082P07AtanDown = N3.frac (34317961463) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34317961463 : Int) * (34317961463 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1177722478975953100369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P07AtanDown ^ 2) = (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) := pow_two q11EdgeS002G010082P07AtanDown
  have hBridge8 : (q11EdgeS002G010082P07AtanDown ^ 2) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P07AtanDown ^ 2)) = N3.frac (-1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P07AtanH1 = N3.frac (37296238803213882875629882739895396086806682916439004549783612416531367056397429949421819856123) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_689a849f1516d87f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P07AtanH2 = N3.frac (295643537134633658525103127313595083227486935091135194202880989070811253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cfb499977e9e49a1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1177722478975953100369 : Int) * (295643537134633658525103127313595083227486935091135194202880989070811253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-348186039447419998610993581909912329424452998507497361972263087537599363229032380847363652357 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P07AtanDown ^ 2)) * q11EdgeS002G010082P07AtanH2) = N3.frac (-348186039447419998610993581909912329424452998507497361972263087537599363229032380847363652357) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-348186039447419998610993581909912329424452998507497361972263087537599363229032380847363652357 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37296238803213882875629882739895396086806682916439004549783612416531367056397429949421819856123 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082P07AtanDown ^ 2)) * q11EdgeS002G010082P07AtanH2)) = N3.frac (37296238803213882875629882739895396086806682916439004549783612416531367056397429949421819856123) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37296238803213882875629882739895396086806682916439004549783612416531367056397429949421819856123 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37296238803213882875629882739895396086806682916439004549783612416531367056397429949421819856123 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082P07AtanDown ^ 2)) * q11EdgeS002G010082P07AtanH2)) = q11EdgeS002G010082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P07AtanDown ^ 2) 1 4 q11EdgeS002G010082P07AtanH2 q11EdgeS002G010082P07AtanH1 q11EdgeS002G010082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f2c8199f643e49fe : q11EdgeS002G010082P07AtanH0 = N3.frac (8489072348086879216012791839302178508028690733831196230204280506530533817819494294173908534440310040481829926792610453) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G010082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P07AtanH0_exact : hsum (-q11EdgeS002G010082P07AtanDown ^ 2) 0 6 = q11EdgeS002G010082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G010082P07AtanDown = N3.frac (34317961463) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34317961463 : Int) * (34317961463 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1177722478975953100369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P07AtanDown ^ 2) = (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) := pow_two q11EdgeS002G010082P07AtanDown
  have hBridge8 : (q11EdgeS002G010082P07AtanDown ^ 2) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P07AtanDown ^ 2)) = N3.frac (-1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P07AtanH0 = N3.frac (8489072348086879216012791839302178508028690733831196230204280506530533817819494294173908534440310040481829926792610453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f2c8199f643e49fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P07AtanH1 = N3.frac (37296238803213882875629882739895396086806682916439004549783612416531367056397429949421819856123) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_689a849f1516d87f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1177722478975953100369 : Int) * (37296238803213882875629882739895396086806682916439004549783612416531367056397429949421819856123 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-43924618819800188396387782385172856633890301928977063823271783826430303320370378860493501383204502980355447358209387 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P07AtanDown ^ 2)) * q11EdgeS002G010082P07AtanH1) = N3.frac (-43924618819800188396387782385172856633890301928977063823271783826430303320370378860493501383204502980355447358209387) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-43924618819800188396387782385172856633890301928977063823271783826430303320370378860493501383204502980355447358209387 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8489072348086879216012791839302178508028690733831196230204280506530533817819494294173908534440310040481829926792610453 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082P07AtanDown ^ 2)) * q11EdgeS002G010082P07AtanH1)) = N3.frac (8489072348086879216012791839302178508028690733831196230204280506530533817819494294173908534440310040481829926792610453) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8489072348086879216012791839302178508028690733831196230204280506530533817819494294173908534440310040481829926792610453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8489072348086879216012791839302178508028690733831196230204280506530533817819494294173908534440310040481829926792610453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082P07AtanDown ^ 2)) * q11EdgeS002G010082P07AtanH1)) = q11EdgeS002G010082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P07AtanDown ^ 2) 0 5 q11EdgeS002G010082P07AtanH1 q11EdgeS002G010082P07AtanH0 q11EdgeS002G010082P07AtanH1_exact hBridge33
theorem q11EdgeS002G010082P07AtanP0_exact : (q11EdgeS002G010082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G010082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G010082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cf2cb6603025f4c1 : q11EdgeS002G010082P07AtanP1 = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G010082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P07AtanP1_exact : (q11EdgeS002G010082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G010082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G010082P07AtanP1 = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cf2cb6603025f4c1
  have hBridge2 : q11EdgeS002G010082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082P07AtanDown = N3.frac (34317961463) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34317961463 : Int) * (34317961463 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1177722478975953100369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P07AtanDown ^ 2) = (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) := pow_two q11EdgeS002G010082P07AtanDown
  have hBridge10 : (q11EdgeS002G010082P07AtanDown ^ 2) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1177722478975953100369 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1177722478975953100369 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P07AtanP0 * (q11EdgeS002G010082P07AtanDown ^ 2)) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1177722478975953100369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1177722478975953100369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P07AtanP0 * (q11EdgeS002G010082P07AtanDown ^ 2)) = q11EdgeS002G010082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P07AtanDown ^ 2) 0 q11EdgeS002G010082P07AtanP0 q11EdgeS002G010082P07AtanP1 q11EdgeS002G010082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_92b719f560726883 : q11EdgeS002G010082P07AtanP2 = N3.frac (1387030237485264292509207242883863387936161) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G010082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P07AtanP2_exact : (q11EdgeS002G010082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G010082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G010082P07AtanP2 = N3.frac (1387030237485264292509207242883863387936161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_92b719f560726883
  have hBridge2 : q11EdgeS002G010082P07AtanP1 = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cf2cb6603025f4c1
  have hBridge3 : q11EdgeS002G010082P07AtanDown = N3.frac (34317961463) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34317961463 : Int) * (34317961463 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1177722478975953100369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P07AtanDown ^ 2) = (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) := pow_two q11EdgeS002G010082P07AtanDown
  have hBridge10 : (q11EdgeS002G010082P07AtanDown ^ 2) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1177722478975953100369 : Int) * (1177722478975953100369 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1387030237485264292509207242883863387936161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P07AtanP1 * (q11EdgeS002G010082P07AtanDown ^ 2)) = N3.frac (1387030237485264292509207242883863387936161) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1387030237485264292509207242883863387936161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1387030237485264292509207242883863387936161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P07AtanP1 * (q11EdgeS002G010082P07AtanDown ^ 2)) = q11EdgeS002G010082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P07AtanDown ^ 2) 1 q11EdgeS002G010082P07AtanP1 q11EdgeS002G010082P07AtanP2 q11EdgeS002G010082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_355d3f53e0b43141 : q11EdgeS002G010082P07AtanP3 = N3.frac (1633536689705750411638154440130461566624507724783902520197543409) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G010082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P07AtanP3_exact : (q11EdgeS002G010082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G010082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G010082P07AtanP3 = N3.frac (1633536689705750411638154440130461566624507724783902520197543409) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_355d3f53e0b43141
  have hBridge2 : q11EdgeS002G010082P07AtanP2 = N3.frac (1387030237485264292509207242883863387936161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_92b719f560726883
  have hBridge3 : q11EdgeS002G010082P07AtanDown = N3.frac (34317961463) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34317961463 : Int) * (34317961463 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1177722478975953100369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P07AtanDown ^ 2) = (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) := pow_two q11EdgeS002G010082P07AtanDown
  have hBridge10 : (q11EdgeS002G010082P07AtanDown ^ 2) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1387030237485264292509207242883863387936161 : Int) * (1177722478975953100369 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1633536689705750411638154440130461566624507724783902520197543409 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P07AtanP2 * (q11EdgeS002G010082P07AtanDown ^ 2)) = N3.frac (1633536689705750411638154440130461566624507724783902520197543409) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1633536689705750411638154440130461566624507724783902520197543409 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1633536689705750411638154440130461566624507724783902520197543409 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P07AtanP2 * (q11EdgeS002G010082P07AtanDown ^ 2)) = q11EdgeS002G010082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P07AtanDown ^ 2) 2 q11EdgeS002G010082P07AtanP2 q11EdgeS002G010082P07AtanP3 q11EdgeS002G010082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_518c0d33ed107ce1 : q11EdgeS002G010082P07AtanP4 = N3.frac (1923852879698428662528847527143104645547344691948824858658735718289912634351011417921) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G010082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P07AtanP4_exact : (q11EdgeS002G010082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G010082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G010082P07AtanP4 = N3.frac (1923852879698428662528847527143104645547344691948824858658735718289912634351011417921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_518c0d33ed107ce1
  have hBridge2 : q11EdgeS002G010082P07AtanP3 = N3.frac (1633536689705750411638154440130461566624507724783902520197543409) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_355d3f53e0b43141
  have hBridge3 : q11EdgeS002G010082P07AtanDown = N3.frac (34317961463) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34317961463 : Int) * (34317961463 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1177722478975953100369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P07AtanDown ^ 2) = (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) := pow_two q11EdgeS002G010082P07AtanDown
  have hBridge10 : (q11EdgeS002G010082P07AtanDown ^ 2) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1633536689705750411638154440130461566624507724783902520197543409 : Int) * (1177722478975953100369 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1923852879698428662528847527143104645547344691948824858658735718289912634351011417921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P07AtanP3 * (q11EdgeS002G010082P07AtanDown ^ 2)) = N3.frac (1923852879698428662528847527143104645547344691948824858658735718289912634351011417921) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1923852879698428662528847527143104645547344691948824858658735718289912634351011417921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1923852879698428662528847527143104645547344691948824858658735718289912634351011417921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P07AtanP3 * (q11EdgeS002G010082P07AtanDown ^ 2)) = q11EdgeS002G010082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P07AtanDown ^ 2) 3 q11EdgeS002G010082P07AtanP3 q11EdgeS002G010082P07AtanP4 q11EdgeS002G010082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_550c9d19074b1c48 : q11EdgeS002G010082P07AtanP5 = N3.frac (2265764782663459479735210287083752223783122316884254524810536839985677169322221503193227571768918718312849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G010082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P07AtanP5_exact : (q11EdgeS002G010082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G010082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G010082P07AtanP5 = N3.frac (2265764782663459479735210287083752223783122316884254524810536839985677169322221503193227571768918718312849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_550c9d19074b1c48
  have hBridge2 : q11EdgeS002G010082P07AtanP4 = N3.frac (1923852879698428662528847527143104645547344691948824858658735718289912634351011417921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_518c0d33ed107ce1
  have hBridge3 : q11EdgeS002G010082P07AtanDown = N3.frac (34317961463) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34317961463 : Int) * (34317961463 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1177722478975953100369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P07AtanDown ^ 2) = (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) := pow_two q11EdgeS002G010082P07AtanDown
  have hBridge10 : (q11EdgeS002G010082P07AtanDown ^ 2) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1923852879698428662528847527143104645547344691948824858658735718289912634351011417921 : Int) * (1177722478975953100369 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2265764782663459479735210287083752223783122316884254524810536839985677169322221503193227571768918718312849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P07AtanP4 * (q11EdgeS002G010082P07AtanDown ^ 2)) = N3.frac (2265764782663459479735210287083752223783122316884254524810536839985677169322221503193227571768918718312849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2265764782663459479735210287083752223783122316884254524810536839985677169322221503193227571768918718312849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2265764782663459479735210287083752223783122316884254524810536839985677169322221503193227571768918718312849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P07AtanP4 * (q11EdgeS002G010082P07AtanDown ^ 2)) = q11EdgeS002G010082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P07AtanDown ^ 2) 4 q11EdgeS002G010082P07AtanP4 q11EdgeS002G010082P07AtanP5 q11EdgeS002G010082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_99748de21cc6a942 : q11EdgeS002G010082P07AtanP6 = N3.frac (2668442116614821102873639383930150269385439887984962001560920607306381461665505972159574739049603878663642184288004758439341281) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G010082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P07AtanP6_exact : (q11EdgeS002G010082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G010082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G010082P07AtanP6 = N3.frac (2668442116614821102873639383930150269385439887984962001560920607306381461665505972159574739049603878663642184288004758439341281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_99748de21cc6a942
  have hBridge2 : q11EdgeS002G010082P07AtanP5 = N3.frac (2265764782663459479735210287083752223783122316884254524810536839985677169322221503193227571768918718312849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_550c9d19074b1c48
  have hBridge3 : q11EdgeS002G010082P07AtanDown = N3.frac (34317961463) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34317961463 : Int) * (34317961463 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1177722478975953100369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P07AtanDown ^ 2) = (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanDown) := pow_two q11EdgeS002G010082P07AtanDown
  have hBridge10 : (q11EdgeS002G010082P07AtanDown ^ 2) = N3.frac (1177722478975953100369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2265764782663459479735210287083752223783122316884254524810536839985677169322221503193227571768918718312849 : Int) * (1177722478975953100369 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2668442116614821102873639383930150269385439887984962001560920607306381461665505972159574739049603878663642184288004758439341281 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P07AtanP5 * (q11EdgeS002G010082P07AtanDown ^ 2)) = N3.frac (2668442116614821102873639383930150269385439887984962001560920607306381461665505972159574739049603878663642184288004758439341281) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2668442116614821102873639383930150269385439887984962001560920607306381461665505972159574739049603878663642184288004758439341281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2668442116614821102873639383930150269385439887984962001560920607306381461665505972159574739049603878663642184288004758439341281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P07AtanP5 * (q11EdgeS002G010082P07AtanDown ^ 2)) = q11EdgeS002G010082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P07AtanDown ^ 2) 5 q11EdgeS002G010082P07AtanP5 q11EdgeS002G010082P07AtanP6 q11EdgeS002G010082P07AtanP5_exact hBridge19
def q11EdgeS002G010082P07AtanSeries : QI := ⟨((286157240979101326123109831883441025593519408862460331165071873545950486925048435682388528370963918670127539748156788340913351494948228116666380839668657 : Rat) / (45045 * 2 ^ 494)), ((286157240981831333116116089803645643247311957906367737132720483807037882433853333753086303085202880979302760485013621208109569191344700180073410424091727 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G010082P07AtanShifted : QI := ⟨((286157240979101326123109831883441025593519408862460331165071873545950486925048435682388528370963918670127539748156788340913351494948228116666380839668657 : Rat) / (45045 * 2 ^ 494)), ((286157240981831333116116089803645643247311957906367737132720483807037882433853333753086303085202880979302760485013621208109569191344700180073410424091727 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G010082P07AtanPositive : QI := ⟨((63568254221012521976321416059500176728208769212160030127282056898795290907049299229946296238763895372209367629569071288938307680592316431565981940223061714599981664813 : Rat) / (859165191650390625 * 2 ^ 494)), ((63568254221064592727597924005322804297203661984679043413213257957877334846811083239553167043790944083512482113433062509917660389051814100622367949084312448228980635091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G010082P07AtanValue : QI := ⟨((1590543603511 : Rat) / 1099511627776), ((795271801757 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_bbea50c243d80e2f : q11EdgeS002G010082P07AtanSeries.lo = N3.frac (286157240979101326123109831883441025593519408862460331165071873545950486925048435682388528370963918670127539748156788340913351494948228116666380839668657) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G010082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b3ceadf072f569f : q11EdgeS002G010082P07AtanSeries.hi = N3.frac (286157240981831333116116089803645643247311957906367737132720483807037882433853333753086303085202880979302760485013621208109569191344700180073410424091727) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G010082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P07AtanSeries_exact : atser q11EdgeS002G010082P07AtanRatio = q11EdgeS002G010082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G010082P07AtanRatio q11EdgeS002G010082P07AtanDown q11EdgeS002G010082P07AtanUp q11EdgeS002G010082P07AtanH0 q11EdgeS002G010082P07AtanP6 q11EdgeS002G010082P07AtanSeries
    q11EdgeS002G010082P07AtanDown_exact q11EdgeS002G010082P07AtanUp_exact q11EdgeS002G010082P07AtanH0_exact q11EdgeS002G010082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P07AtanDown = N3.frac (34317961463) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G010082P07AtanUp = N3.frac (137271845853) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G010082P07AtanH0 = N3.frac (8489072348086879216012791839302178508028690733831196230204280506530533817819494294173908534440310040481829926792610453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f2c8199f643e49fe
  have hBridge7 : q11EdgeS002G010082P07AtanP6 = N3.frac (2668442116614821102873639383930150269385439887984962001560920607306381461665505972159574739049603878663642184288004758439341281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_99748de21cc6a942
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (34317961463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34317961463 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G010082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (34317961463 : Int) * (8489072348086879216012791839302178508028690733831196230204280506530533817819494294173908534440310040481829926792610453 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (291327657698264442711062642856213050850475444701964182575341375040756979392747667877608578505009368243027409379388916719224972739 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanH0) = N3.frac (291327657698264442711062642856213050850475444701964182575341375040756979392747667877608578505009368243027409379388916719224972739) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34317961463 : Int) * (2668442116614821102873639383930150269385439887984962001560920607306381461665505972159574739049603878663642184288004758439341281 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (91575493724233582623056714936273958428568594769170962693087019248342955235414445748968636781172587153394200419616891393281938104463054103 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanP6) = N3.frac (91575493724233582623056714936273958428568594769170962693087019248342955235414445748968636781172587153394200419616891393281938104463054103) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (91575493724233582623056714936273958428568594769170962693087019248342955235414445748968636781172587153394200419616891393281938104463054103 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (91575493724233582623056714936273958428568594769170962693087019248342955235414445748968636781172587153394200419616891393281938104463054103 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanP6) / (13 : Rat)) = N3.frac (91575493724233582623056714936273958428568594769170962693087019248342955235414445748968636781172587153394200419616891393281938104463054103) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((291327657698264442711062642856213050850475444701964182575341375040756979392747667877608578505009368243027409379388916719224972739 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (91575493724233582623056714936273958428568594769170962693087019248342955235414445748968636781172587153394200419616891393281938104463054103 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (286157240979101326123109831883441025593519408862460331165071873545950486925048435682388528370963918670127539748156788340913351494948228116666380839668657 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanH0) - ((q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanP6) / (13 : Rat))) = N3.frac (286157240979101326123109831883441025593519408862460331165071873545950486925048435682388528370963918670127539748156788340913351494948228116666380839668657) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((291327657698264442711062642856213050850475444701964182575341375040756979392747667877608578505009368243027409379388916719224972739 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (91575493724233582623056714936273958428568594769170962693087019248342955235414445748968636781172587153394200419616891393281938104463054103 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (286157240979735944294618770611018808628027787394370311526822228317413579968439452362169950480004271323021065777129810149821296552303671947730309804602447 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanH0) + ((q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanP6) / (13 : Rat))) = N3.frac (286157240979735944294618770611018808628027787394370311526822228317413579968439452362169950480004271323021065777129810149821296552303671947730309804602447) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((137271845853 : Int) * 274877906944 - (34317961463 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G010082P07AtanUp - q11EdgeS002G010082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((286157240979735944294618770611018808628027787394370311526822228317413579968439452362169950480004271323021065777129810149821296552303671947730309804602447 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (286157240981831333116116089803645643247311957906367737132720483807037882433853333753086303085202880979302760485013621208109569191344700180073410424091727 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanH0) + ((q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G010082P07AtanUp - q11EdgeS002G010082P07AtanDown)) = N3.frac (286157240981831333116116089803645643247311957906367737132720483807037882433853333753086303085202880979302760485013621208109569191344700180073410424091727) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G010082P07AtanSeries.lo = N3.frac (286157240979101326123109831883441025593519408862460331165071873545950486925048435682388528370963918670127539748156788340913351494948228116666380839668657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bbea50c243d80e2f
  have hBridge52 : q11EdgeS002G010082P07AtanSeries.hi = N3.frac (286157240981831333116116089803645643247311957906367737132720483807037882433853333753086303085202880979302760485013621208109569191344700180073410424091727) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8b3ceadf072f569f
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (286157240979101326123109831883441025593519408862460331165071873545950486925048435682388528370963918670127539748156788340913351494948228116666380839668657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (286157240979101326123109831883441025593519408862460331165071873545950486925048435682388528370963918670127539748156788340913351494948228116666380839668657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanH0) - ((q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanP6) / (13 : Rat))) = q11EdgeS002G010082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (286157240981831333116116089803645643247311957906367737132720483807037882433853333753086303085202880979302760485013621208109569191344700180073410424091727 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (286157240981831333116116089803645643247311957906367737132720483807037882433853333753086303085202880979302760485013621208109569191344700180073410424091727 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanH0) + ((q11EdgeS002G010082P07AtanDown * q11EdgeS002G010082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G010082P07AtanUp - q11EdgeS002G010082P07AtanDown)) = q11EdgeS002G010082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_204d5496d5e0c58f : q11EdgeS002G010082P07AtanShifted.lo = N3.frac (286157240979101326123109831883441025593519408862460331165071873545950486925048435682388528370963918670127539748156788340913351494948228116666380839668657) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G010082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d6d633268230007 : q11EdgeS002G010082P07AtanShifted.hi = N3.frac (286157240981831333116116089803645643247311957906367737132720483807037882433853333753086303085202880979302760485013621208109569191344700180073410424091727) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G010082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P07AtanShifted_exact : atanS q11EdgeS002G010082P07AtanReduced = q11EdgeS002G010082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G010082P07AtanReduced q11EdgeS002G010082P07AtanRatio q11EdgeS002G010082P07AtanIndex q11EdgeS002G010082P07AtanSeries q11EdgeS002G010082P07AtanShifted
    q11EdgeS002G010082P07AtanIndex_exact q11EdgeS002G010082P07AtanRatio_exact q11EdgeS002G010082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P07AtanSeries.lo = N3.frac (286157240979101326123109831883441025593519408862460331165071873545950486925048435682388528370963918670127539748156788340913351494948228116666380839668657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bbea50c243d80e2f
  have hBridge5 : q11EdgeS002G010082P07AtanSeries.hi = N3.frac (286157240981831333116116089803645643247311957906367737132720483807037882433853333753086303085202880979302760485013621208109569191344700180073410424091727) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8b3ceadf072f569f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (286157240979101326123109831883441025593519408862460331165071873545950486925048435682388528370963918670127539748156788340913351494948228116666380839668657 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (286157240979101326123109831883441025593519408862460331165071873545950486925048435682388528370963918670127539748156788340913351494948228116666380839668657 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G010082P07AtanSeries.lo) = N3.frac (286157240979101326123109831883441025593519408862460331165071873545950486925048435682388528370963918670127539748156788340913351494948228116666380839668657) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (286157240981831333116116089803645643247311957906367737132720483807037882433853333753086303085202880979302760485013621208109569191344700180073410424091727 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (286157240981831333116116089803645643247311957906367737132720483807037882433853333753086303085202880979302760485013621208109569191344700180073410424091727 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G010082P07AtanSeries.hi) = N3.frac (286157240981831333116116089803645643247311957906367737132720483807037882433853333753086303085202880979302760485013621208109569191344700180073410424091727) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G010082P07AtanShifted.lo = N3.frac (286157240979101326123109831883441025593519408862460331165071873545950486925048435682388528370963918670127539748156788340913351494948228116666380839668657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_204d5496d5e0c58f
  have hBridge17 : q11EdgeS002G010082P07AtanShifted.hi = N3.frac (286157240981831333116116089803645643247311957906367737132720483807037882433853333753086303085202880979302760485013621208109569191344700180073410424091727) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0d6d633268230007
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (286157240979101326123109831883441025593519408862460331165071873545950486925048435682388528370963918670127539748156788340913351494948228116666380839668657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (286157240979101326123109831883441025593519408862460331165071873545950486925048435682388528370963918670127539748156788340913351494948228116666380839668657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G010082P07AtanSeries.lo) = q11EdgeS002G010082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (286157240981831333116116089803645643247311957906367737132720483807037882433853333753086303085202880979302760485013621208109569191344700180073410424091727 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (286157240981831333116116089803645643247311957906367737132720483807037882433853333753086303085202880979302760485013621208109569191344700180073410424091727 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G010082P07AtanSeries.hi) = q11EdgeS002G010082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G010082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b3601f96a6402e08 : q11EdgeS002G010082P07AtanPositive.lo = N3.frac (63568254221012521976321416059500176728208769212160030127282056898795290907049299229946296238763895372209367629569071288938307680592316431565981940223061714599981664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G010082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c8e4918df2412fb : q11EdgeS002G010082P07AtanPositive.hi = N3.frac (63568254221064592727597924005322804297203661984679043413213257957877334846811083239553167043790944083512482113433062509917660389051814100622367949084312448228980635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G010082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P07AtanPositive_exact : atanP q11EdgeS002G010082P07AtanMagnitude = q11EdgeS002G010082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G010082P07AtanMagnitude q11EdgeS002G010082P07AtanReduced q11EdgeS002G010082P07AtanShifted q11EdgeS002G010082P07AtanPositive
    q11EdgeS002G010082P07AtanReduced_exact q11EdgeS002G010082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P07AtanMagnitude = N3.frac (1275236152771096987) (159210704250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (159210704250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159210704249999999 rfl
  have hInt7 : (1 : Int) * 159210704250000000 < (1275236152771096987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116025448521096986 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G010082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G010082P07AtanShifted.lo = N3.frac (286157240979101326123109831883441025593519408862460331165071873545950486925048435682388528370963918670127539748156788340913351494948228116666380839668657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_204d5496d5e0c58f
  have hBridge24 : q11EdgeS002G010082P07AtanShifted.hi = N3.frac (286157240981831333116116089803645643247311957906367737132720483807037882433853333753086303085202880979302760485013621208109569191344700180073410424091727) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0d6d633268230007
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (286157240981831333116116089803645643247311957906367737132720483807037882433853333753086303085202880979302760485013621208109569191344700180073410424091727 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (63568254221012521976321416059500176728208769212160030127282056898795290907049299229946296238763895372209367629569071288938307680592316431565981940223061714599981664813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082P07AtanShifted.hi) = N3.frac (63568254221012521976321416059500176728208769212160030127282056898795290907049299229946296238763895372209367629569071288938307680592316431565981940223061714599981664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (286157240979101326123109831883441025593519408862460331165071873545950486925048435682388528370963918670127539748156788340913351494948228116666380839668657 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (63568254221064592727597924005322804297203661984679043413213257957877334846811083239553167043790944083512482113433062509917660389051814100622367949084312448228980635091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082P07AtanShifted.lo) = N3.frac (63568254221064592727597924005322804297203661984679043413213257957877334846811083239553167043790944083512482113433062509917660389051814100622367949084312448228980635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G010082P07AtanPositive.lo = N3.frac (63568254221012521976321416059500176728208769212160030127282056898795290907049299229946296238763895372209367629569071288938307680592316431565981940223061714599981664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b3601f96a6402e08
  have hBridge46 : q11EdgeS002G010082P07AtanPositive.hi = N3.frac (63568254221064592727597924005322804297203661984679043413213257957877334846811083239553167043790944083512482113433062509917660389051814100622367949084312448228980635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9c8e4918df2412fb
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (63568254221012521976321416059500176728208769212160030127282056898795290907049299229946296238763895372209367629569071288938307680592316431565981940223061714599981664813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (63568254221012521976321416059500176728208769212160030127282056898795290907049299229946296238763895372209367629569071288938307680592316431565981940223061714599981664813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082P07AtanShifted.hi) = q11EdgeS002G010082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (63568254221064592727597924005322804297203661984679043413213257957877334846811083239553167043790944083512482113433062509917660389051814100622367949084312448228980635091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (63568254221064592727597924005322804297203661984679043413213257957877334846811083239553167043790944083512482113433062509917660389051814100622367949084312448228980635091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082P07AtanShifted.lo) = q11EdgeS002G010082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G010082P07AtanValue_exact : atanI q11EdgeS002G010082P07AtanArgument = q11EdgeS002G010082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G010082P07AtanArgument q11EdgeS002G010082P07AtanMagnitude q11EdgeS002G010082P07AtanPositive q11EdgeS002G010082P07AtanValue
    q11EdgeS002G010082P07AtanMagnitude_exact q11EdgeS002G010082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P07AtanArgument = N3.frac (1275236152771096987) (159210704250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (159210704250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159210704249999999 rfl
  have hInt7 : (0 : Int) * 159210704250000000 ≤ (1275236152771096987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1275236152771096987 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G010082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082P07AtanPositive.lo = N3.frac (63568254221012521976321416059500176728208769212160030127282056898795290907049299229946296238763895372209367629569071288938307680592316431565981940223061714599981664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b3601f96a6402e08
  have hBridge10 : q11EdgeS002G010082P07AtanPositive.hi = N3.frac (63568254221064592727597924005322804297203661984679043413213257957877334846811083239553167043790944083512482113433062509917660389051814100622367949084312448228980635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9c8e4918df2412fb
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1590543603511 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (63568254221012521976321416059500176728208769212160030127282056898795290907049299229946296238763895372209367629569071288938307680592316431565981940223061714599981664813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33715932108812840371644597271752610098802118710678830949066486228261838105483656687238768639242966452431446323671443514203758625044956451014506392731384978296052645888 rfl
  have hInt13 : (63568254221012521976321416059500176728208769212160030127282056898795290907049299229946296238763895372209367629569071288938307680592316431565981940223061714599981664813 : Int) * 1099511627776 < ((1590543603511 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10227556468994619022912917483257757476962132331928552016699365411214683761746450299735977739661719747848054961442231900897945770103025052617318912868615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G010082P07AtanPositive.lo) = N3.frac (1590543603511) 1099511627776 := root129_rdn_cert (1590543603511 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1590543603514 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (63568254221064592727597924005322804297203661984679043413213257957877334846811083239553167043790944083512482113433062509917660389051814100622367949084312448228980635091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3081351448750402962964825520720175490231594549049461435568063489944020451601983382311128155564090343651517324625910049136997306213719974576610045226226466087675887615 rfl
  have hInt17 : (63568254221064592727597924005322804297203661984679043413213257957877334846811083239553167043790944083512482113433062509917660389051814100622367949084312448228980635091 : Int) * 1099511627776 ≤ (1590543603514 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40862137129057056431592689234290192085532656493557921530197788149532501415628123604663618223340595856627983960487765365964707088934261529055215260373773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G010082P07AtanPositive.hi) = N3.frac (1590543603514) 1099511627776 := root129_rup_cert (1590543603514 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G010082P07AtanValue.lo = N3.frac (1590543603511) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G010082P07AtanValue.hi = N3.frac (795271801757) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1590543603511 : Int) * 1099511627776 = (1590543603511 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G010082P07AtanPositive.lo) = q11EdgeS002G010082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1590543603514 : Int) * 549755813888 = (795271801757 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G010082P07AtanPositive.hi) = q11EdgeS002G010082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G010082P07 : EV := ⟨⟨((-800052556423 : Rat) / 1099511627776), ((-800052556419 : Rat) / 1099511627776)⟩, ⟨((541053818547 : Rat) / 2199023255552), ((270526909275 : Rat) / 1099511627776)⟩, ⟨((1590543603511 : Rat) / 1099511627776), ((795271801757 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G010082P07AtU_exact : edge q11EdgeS002G010082P07U q11EdgeS002G010082Y = q11EdgeS002G010082P07 := by
  refine q11Edge082_exact q11EdgeS002G010082P07U q11EdgeS002G010082Y q11EdgeS002G010082P07LogArgument q11EdgeS002G010082P07AtanArgument q11EdgeS002G010082P07LogValue q11EdgeS002G010082P07AtanValue q11EdgeS002G010082P07
    q11EdgeS002G010082P07LogArgument_exact q11EdgeS002G010082P07AtanArgument_exact q11EdgeS002G010082P07LogValue_exact q11EdgeS002G010082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P07U = N3.frac (1275236152771096987) (1004833631766705625) := rfl
  have hBridge5 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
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
  have hInt17 : 0 < (1004833631766705625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004833631766705624 rfl
  have hInt18 : (0 : Int) * 1004833631766705625 ≤ (1275236152771096987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1275236152771096987 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G010082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1607733810826729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1607733810826728 rfl
  have hInt22 : (0 : Int) * 1607733810826729 ≤ (254737126800000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254737126800000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G010082P07LogValue.lo = N3.frac (541053818547) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G010082P07LogValue.hi = N3.frac (270526909275) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (541053818547 : Int) * (2199023255552 : Int) = (541053818547 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P07LogValue.lo) = N3.frac (541053818547) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (270526909275 : Int) * (1099511627776 : Int) = (270526909275 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P07LogValue.hi) = N3.frac (270526909275) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G010082P07AtanValue.lo = N3.frac (1590543603511) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G010082P07AtanValue.hi = N3.frac (795271801757) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((541053818547 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1657969437005 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1657969437005) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1004833631766705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441930504843152113769906176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1275236152771096987 : Int) * (-1657969437005 : Int) * (441930504843152113769906176000 : Int) = (-422860513251663568434528360787 : Int) * 1004833631766705625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P07LogValue.lo) - (1 : Rat))) = N3.frac (-422860513251663568434528360787) (441930504843152113769906176000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (254737126800000 : Int) * (1590543603511 : Int) * (13810328276348503555309568 : Int) = (3165394590691488532771875 : Int) * 1607733810826729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G010082Y * q11EdgeS002G010082P07AtanValue.lo) = N3.frac (3165394590691488532771875) (13810328276348503555309568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441930504843152113769906176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441930504843152113769906176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-422860513251663568434528360787 : Int) * 13810328276348503555309568 + (3165394590691488532771875 : Int) * 441930504843152113769906176000) * (441930504843152113769906176000 : Int) = (-321567886349535935385828360787 : Int) * 441930504843152113769906176000 * 13810328276348503555309568 := rfl
  have hBridge57 : ((q11EdgeS002G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P07AtanValue.lo)) = N3.frac (-321567886349535935385828360787) (441930504843152113769906176000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((270526909275 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-828984718501 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P07LogValue.hi) - (1 : Rat)) = N3.frac (-828984718501) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1004833631766705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1104826262107880284424765440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1275236152771096987 : Int) * (-828984718501 : Int) * (1104826262107880284424765440000 : Int) = (-1057151283127246066857164256487 : Int) * 1004833631766705625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1057151283127246066857164256487) (1104826262107880284424765440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6905164138174251777654784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (254737126800000 : Int) * (795271801757 : Int) * (6905164138174251777654784 : Int) = (1582697295348729467090625 : Int) * 1607733810826729 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G010082Y * q11EdgeS002G010082P07AtanValue.hi) = N3.frac (1582697295348729467090625) (6905164138174251777654784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1104826262107880284424765440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6905164138174251777654784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1104826262107880284424765440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1057151283127246066857164256487 : Int) * 6905164138174251777654784 + (1582697295348729467090625 : Int) * 1104826262107880284424765440000) * (1104826262107880284424765440000 : Int) = (-803919715871449352122664256487 : Int) * 1104826262107880284424765440000 * 6905164138174251777654784 := rfl
  have hBridge77 : ((q11EdgeS002G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P07AtanValue.hi)) = N3.frac (-803919715871449352122664256487) (1104826262107880284424765440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441930504843152113769906176000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-800052556423 : Int) * 441930504843152113769906176000 ≤ (-321567886349535935385828360787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 404804448790676542595990028288 rfl
  have hInt80 : (-321567886349535935385828360787 : Int) * 1099511627776 < ((-800052556423 : Int)+1) * 441930504843152113769906176000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37126056052475571173916147711 rfl
  have hBridge81 : (rdn ((q11EdgeS002G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P07AtanValue.lo))) = N3.frac (-800052556423) 1099511627776 := root129_rdn_cert (-800052556423 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1104826262107880284424765440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-800052556419 : Int)-1) * 1104826262107880284424765440000 < (-803919715871449352122664256487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325899864619121958911987417087 rfl
  have hInt84 : (-803919715871449352122664256487 : Int) * 1099511627776 ≤ (-800052556419 : Int) * 1104826262107880284424765440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 778926397488758325512778022912 rfl
  have hBridge85 : (rup ((q11EdgeS002G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P07AtanValue.hi))) = N3.frac (-800052556419) 1099511627776 := root129_rup_cert (-800052556419 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G010082P07.g.lo = N3.frac (-800052556423) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-800052556423 : Int) * 1099511627776 = (-800052556423 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P07AtanValue.lo))) = q11EdgeS002G010082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G010082P07.g.hi = N3.frac (-800052556419) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-800052556419 : Int) * 1099511627776 = (-800052556419 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P07AtanValue.hi))) = q11EdgeS002G010082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G010082P07.l.lo = N3.frac (541053818547) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (541053818547 : Int) * 2199023255552 = (541053818547 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P07LogValue.lo) = q11EdgeS002G010082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G010082P07.l.hi = N3.frac (270526909275) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (270526909275 : Int) * 1099511627776 = (270526909275 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P07LogValue.hi) = q11EdgeS002G010082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G010082P07.a.lo = N3.frac (1590543603511) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1590543603511 : Int) * 1099511627776 = (1590543603511 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G010082P07AtanValue.lo = q11EdgeS002G010082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G010082P07.a.hi = N3.frac (795271801757) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (795271801757 : Int) * 549755813888 = (795271801757 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G010082P07AtanValue.hi = q11EdgeS002G010082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G010082P07_exact : edge (q11EdgeS002G010082X - pinnedEdge 7) q11EdgeS002G010082Y = q11EdgeS002G010082P07 := by
  rw [q11EdgeS002G010082P07U_exact]
  exact q11EdgeS002G010082P07AtU_exact

end Li2Lean.P0.Q11Data
end
